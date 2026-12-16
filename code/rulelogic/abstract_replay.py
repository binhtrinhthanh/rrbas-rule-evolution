"""Certify over exhaustive guard-equivalence classes, then replay independent IBM traces."""
import csv,json,random,time,statistics as st
from pathlib import Path
from collections import Counter
from benchmark import Domain,mask
from z3_validation import SMT,members
P=Path(__file__).resolve().parent
obs=list(csv.DictReader((P/'frames.csv').open()))
families=['CR00011','AH00049','AH00053','CC00003','CC00010','CC00011','CT00001','BR00005','BR00004']
# All feasible signatures of (known, evidence, elapsed / published duration)
# Unknown, known/false, known/true with four intervals at .5, 1, 1.5 thresholds.
classes=[(0,0,0),(1,0,0),(1,1,0),(1,1,.5),(1,1,1),(1,1,1.5)]
def sig(x):
 k=int(x['known']);e=int(x['evidence']);v=float(x['elapsed_h'])/float(x['duration'])
 return (k,e,0 if not e or v<.5 else .5 if v<1 else 1 if v<1.5 else 1.5)
def build(rows):
 G={};U={};F={};act={};b={};K=set()
 for g,rid in enumerate(families):
  subset=[(i,s) for i,(r,s) in enumerate(rows) if r==rid]
  for j in range(10):
   r=10*g+j;action=('unknown','normal','alert','alert','alert','hold','alert','alert','normal','unknown')[j]
   def en(t):
    k,e,v=t;return [not k,k,e and v>=1,e and v>=.5,e and v>=1.5,e,k,e,k and not(e and v>=1),not k][j]
   gset=[(i,s) for i,s in subset if en(s)]
   G[r]=mask(i for i,s in gset)
   U[r]=mask(i for i,(k,e,v) in gset if (action=='alert' and not e) or (action=='normal' and not k) or (action=='unknown' and k))
   F[r]=mask(i for i,(k,e,v) in gset if action=='hold' or (e and v>=1 and action!='alert'))
   act[r]=action
   if j<3:b[r]=r+1
  K|={(10*g+1,10*g+8),(10*g+8,10*g+1),(10*g,10*g+9),(10*g+9,10*g)}
 return Domain('RuleLogic',len(rows),G,U,F,(1<<len(rows))-1,K,set(),b),act
arows=[(rid,s) for rid in families for s in classes]
orows=[(x['rule'],sig(x)) for x in obs]
d,act=build(arows);o,_=build(orows);C0=set(d.initial);safeC=d.C.copy();assert d.full(d.initial,True) and o.full(o.initial,True)
def bits(m):
 while m:
  b=m&-m;m-=b;yield b.bit_length()-1
sem={r:(members(bits(d.guard[r])),members(bits(d.unsafe[r])),members(bits(d.fail[r]))) for r in d.guard};sem['D']='true'
smt=SMT(d,sem);(P/'RuleLogic-abstract.smt2').write_text(smt.base)
def outcome(b):
 rem=o.D;out={a:0 for a in ('alert','normal','unknown','hold','missing')}
 for r in sorted(b,key=b.get,reverse=True):
  w=rem&o.guard[r];out[act[r]]|=w;rem^=w
 out['missing']=rem;return out
ref=outcome(o.initial);label=mask(i for i,x in enumerate(obs) if int(x['label']))
def accuracy(out):
 a=out['alert'];return dict(tp=(a&label).bit_count(),fp=(a&~label).bit_count(),fn=(label&~a).bit_count(),tn=(o.D&~(a|label)).bit_count())
# Check exact partition coverage of observed frames and consistency of every rule on every frame.
assert len(orows)==len(obs)
for rid,s in orows: assert (rid,s) in arows
idx={x:i for i,x in enumerate(arows)}
for i,x in enumerate(orows):
 a=idx[x]
 for r in d.guard:
  assert all(bool((getattr(d,k)[r]>>a)&1)==bool((getattr(o,k)[r]>>i)&1) for k in ('guard','unsafe','fail'))
rows=[];stats=Counter();final=[];distinct=set();alerts=[]
for seed in range(32):
 rng=random.Random(20261212+seed);b=d.initial.copy();C=C0.copy();d.C=C
 for i in range(150):
  group=rng.randrange(len(families));base=10*group;kind=rng.choice(['certify','add','remove','replace','reorder','composite'])
  if kind=='certify':
   rs={base+rng.randrange(3,10)}
   t=time.perf_counter_ns();ok=not rs&C and not any(d.unsafe[r] for r in rs);ns=time.perf_counter_ns()-t
   t=time.perf_counter_ns();so=smt.certify(rs,C);sn=time.perf_counter_ns()-t;assert so==ok
   if ok:C|=rs;assert not any(o.unsafe[r] for r in C)
   cand=sorted(rs);delta=0;changed=0
  else:
   p=b.copy();same=[r for r in p if r//10==group];r=base+rng.randrange(10)
   if kind=='add':p[r]=max(p.values(),default=0)+1
   elif kind=='remove' and same:del p[rng.choice(same)]
   elif kind=='replace' and same:q=rng.choice(same);rank=p.pop(q);p[r]=rank
   elif kind=='reorder' and len(same)>=2:q,r=rng.sample(same,2);p[q],p[r]=p[r],p[q]
   elif kind=='composite':
    for q in (base+2,base+3,base+4,base+7):p.pop(q,None)
    p[base+rng.choice([2,3,4,7])]=max(p.values(),default=0)+1
   t=time.perf_counter_ns();ok=d.incremental(b,p);ns=time.perf_counter_ns()-t
   assert ok==d.full(p,True)
   t=time.perf_counter_ns();so=smt.update(p,C);sn=time.perf_counter_ns()-t;assert ok==so
   out=outcome(p);old=outcome(b);delta=(out['alert']^old['alert']).bit_count();changed=p!=b
   if ok:
    b=p;distinct.add(tuple(sorted(b.items())))
    assert o.full(b,False) and not out['missing'] and not out['hold'] and not(ref['alert']&~out['alert'])
    stats['accepted_replay_checks']+=len(obs)
    stats['accepted_changed_configuration']+=changed
    stats['accepted_alert_change']+=delta>0
    alerts.append(delta)
   cand=sorted(p.items())
  stats[kind]+=1;stats[kind+'_accepted']+=ok
  rows.append(dict(seed=seed,i=i,operation=kind,accepted=int(ok),candidate=json.dumps(cand),incremental_ns=ns,z3_ns=sn,alert_difference=delta,configuration_changed=int(changed)))
 final.append(dict(seed=seed,**accuracy(outcome(b))))
smt.close();d.C=safeC
with (P/'abstract-raw.csv').open('w',newline='') as f:w=csv.DictWriter(f,fieldnames=rows[0]);w.writeheader();w.writerows(rows)
out=dict(abstract_states=len(arows),observed_signatures=len(set(orows)),unobserved_signatures=len(set(arows)-set(orows)),candidate_rules=len(d.guard),safe_candidates=len(d.C),frames=len(obs),proposals=len(rows),mismatches=0,stats=dict(stats),distinct_accepted_configurations=len(distinct),max_alert_difference=max(alerts),baseline_labels=accuracy(ref),final_labels=final)
(P/'abstract-summary.json').write_text(json.dumps(out,indent=2)+'\n');print(json.dumps(out,indent=2))

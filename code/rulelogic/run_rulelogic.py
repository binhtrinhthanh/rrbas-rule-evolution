"""IBM RuleLogic trace-based finite reactive monitoring abstraction.
No deployment or equipment-control recommendations."""
import json,csv,random,statistics as st,time,hashlib,sys
from pathlib import Path
from datetime import datetime,timedelta
from collections import Counter,defaultdict
from benchmark import Domain,mask
from z3_validation import SMT,members
P=Path(__file__).resolve().parent
SRC=Path(sys.argv[1]) if len(sys.argv)>1 else P/'source'
rules=json.load(open(SRC/'rules.json'));truth={x['id']:x for x in json.load(open(SRC/'ground_truth.json'))}
# Explicit source predicates with unambiguous required sensor mapping; optional run status defaults only where published.
spec={
'CR00011':(3,['Run Status','Power Input'],lambda a:a[0]==0 and a[1]>5),
'AH00049':(3,['Supply Fan Status','subType','Duct Static Pressure'],lambda a:a[0]==0 and a[1].upper() not in ('MULTI','VAV') and a[2]>.2),
'AH00053':(3,['subType','Supply Fan Status','Supply Fan Current'],lambda a:a[0].upper()!='VAV' and a[1]==1 and a[2]<1),
'CC00003':(4,['Run Status?','Return Air Temperature','Supply Air Temperature'],lambda a:a[0]==1 and 3<a[1]-a[2]<10),
'CC00010':(3,['Run Status?','Setpoint Temperature','Supply Air Temperature'],lambda a:a[0]==1 and a[1]<65 and a[2]-a[1]>3),
'CC00011':(3,['Run Status?','Setpoint Temperature','Supply Air Temperature'],lambda a:a[0]==1 and a[1]<65 and a[1]-a[2]>4),
'CT00001':(2,['Condenser Water Pressure Difference','Condenser Water Pressure Difference Setpoint','Outdoor Air Temperature'],lambda a:abs(a[0]-a[1])>5 and a[2]<95),
'BR00005':(4,['Run Status','Conductivity'],lambda a:a[0]==1 and a[1]<.003),
'BR00004':(2,['Run Status','Supply Temperature','Return Temperature'],lambda a:a[0]==1 and a[1]-a[2]<5),
}
def dt(s):return datetime.fromisoformat(s.replace('Z','+00:00'))
def getkey(keys,name):
 opt=name.endswith('?');name=name.rstrip('?')
 matches=[k for k in keys if k.strip().endswith(name)]
 if len(matches)!=1:
  if opt and not matches:return None
  raise ValueError((name,matches))
 return matches[0]
frames=[];traceinfo=[];maps=[]
for f in sorted((SRC/'instances').glob('*.json')):
 inst=json.load(open(f));rid=inst['rule']
 if rid not in spec:continue
 iid=inst['id'];data=json.load(open(SRC/'sensor_data'/f'{iid}.json'));hours,names,cond=spec[rid]
 keys=[getkey(inst['available_sensors'],n) for n in names];maps.append(dict(rule=rid,trace=iid,source_keys=keys,source_sha256=hashlib.sha256((SRC/'sensor_data'/f'{iid}.json').read_bytes()).hexdigest()))
 start=prev=None;items=[];gt=truth[iid]
 for ts,v in sorted(data.items()):
  t=dt(ts);vals=[(1 if k is None else v.get(k)) for k in keys]
  # Optional CRAC running flag: assume ON if not reporting (null or absent).
  vals=[1 if n.endswith('?') and a is None else a for n,a in zip(names,vals)]
  known=all(x is not None for x in vals)
  ev=bool(cond(vals)) if known else False
  if not ev:start=None
  elif start is None or (prev is not None and (t-prev)>timedelta(minutes=15)):start=t
  elapsed=(t-start).total_seconds()/3600 if start else 0
  prev=t
  must=ev and elapsed>=hours
  gtpos=dt(gt['start_datetime_utc'])<=t<=dt(gt['end_datetime_utc'])
  row=dict(frame=len(frames),rule=rid,trace=iid,timestamp=ts,known=int(known),evidence=int(ev),elapsed_h=elapsed,required=int(must),label=int(gtpos),duration=hours)
  frames.append(row);items.append(row)
 traceinfo.append(dict(rule=rid,trace=iid,frames=len(items),known=sum(x['known'] for x in items),evidence=sum(x['evidence'] for x in items),required=sum(x['required'] for x in items),labels=sum(x['label'] for x in items)))
# Fixed source semantics. Candidate alternatives: early alarm, late alarm, hold,
# unsafe unguarded alert, alternative normal fallback. No modification of original trace.
G={};U={};F={};actions={};names={};initial={};C0=set();K=set();H=set()
ordered=list(spec)
for i,rid in enumerate(ordered):
 fs=[x for x in frames if x['rule']==rid];base=10*i
 predicates=[
 ('unknown',lambda x:not x['known'],'unknown'),
 ('normal',lambda x:x['known'],'normal'),
 ('published',lambda x:x['required'],'alert'),
 ('early',lambda x:x['evidence'] and x['elapsed_h']>=x['duration']/2,'alert'),
 ('late',lambda x:x['evidence'] and x['elapsed_h']>=x['duration']*1.5,'alert'),
 ('hold',lambda x:x['evidence'],'hold'),
 ('unsafe',lambda x:x['known'],'alert'),
 ('instant',lambda x:x['evidence'],'alert'),
 ('normal_alternative',lambda x:x['known'] and not x['required'],'normal'),
 ('unknown_alternative',lambda x:not x['known'],'unknown')]
 for j,(name,guard,action) in enumerate(predicates):
  r=base+j;enabled=[x for x in fs if guard(x)]
  G[r]=mask(x['frame'] for x in enabled);U[r]=mask(x['frame'] for x in enabled if action=='alert' and not x['evidence'] or action=='normal' and not x['known'] or action=='unknown' and x['known'])
  F[r]=mask(x['frame'] for x in enabled if action=='hold' or x['required'] and action!='alert')
  actions[r]=action;names[r]=rid+':'+name
  if j in (0,1,2):initial[r]=r+1;C0.add(r)
 # Explicit alternative implementation incompatibility, no blanket output conflict.
 K|={(base+1,base+8),(base+8,base+1),(base,base+9),(base+9,base)}
 # No mandatory precedence between alarm and normal; response contract checks winner.
D=(1<<len(frames))-1
d=Domain('RuleLogic',len(frames),G,U,F,D,K,H,initial)
assert C0<=d.C and d.full(initial,True)
fullC=d.C.copy()
# Separate source-derived state predicates for SMT, from masks for this run; solver independent, encoding shared.
def idx(m):
 while m:
  b=m&-m;m-=b;yield b.bit_length()-1
sem={r:(members(idx(G[r])),members(idx(U[r])),members(idx(F[r]))) for r in G};sem['D']='true'
smt=SMT(d,sem);(P/'RuleLogic-base.smt2').write_text(smt.base)
assert smt.update(initial,C0)
def choose(b,i):
 return max((r for r in b if (G[r]>>i)&1),key=b.get,default=None)
def outcomes(b):
 rem=D;out={a:0 for a in ('alert','normal','unknown','hold','missing')}
 for r in sorted(b,key=b.get,reverse=True):
  w=G[r]&rem;out[actions[r]]|=w;rem^=w
 out['missing']=rem
 return out
baseline=outcomes(initial);assert baseline['alert']==mask(x['frame'] for x in frames if x['required'])
labels=mask(x['frame'] for x in frames if x['label'])
def accuracy(a):
 return dict(tp=(a&labels).bit_count(),fp=(a&~labels).bit_count(),fn=(labels&~a).bit_count(),tn=(D&~(a|labels)).bit_count())
rows=[];stats=Counter();distinct=set();endmetrics=[]
for seed in range(16):
 rng=random.Random(seed);b=initial.copy();C=C0.copy();d.C=C
 for i in range(100):
  group=rng.randrange(len(ordered));base=10*group;kind=rng.choice(['certify','add','remove','replace','reorder','composite'])
  if kind=='certify':
   rs={base+rng.randrange(3,10)};t=time.perf_counter_ns();ok=not rs&C and not any(U[r] for r in rs);ns=time.perf_counter_ns()-t
   t=time.perf_counter_ns();sok=smt.certify(rs,C);s_ns=time.perf_counter_ns()-t;assert ok==sok
   if ok:C|=rs
   rows.append(dict(seed=seed,i=i,operation=kind,accepted=int(ok),candidate=json.dumps(sorted(rs)),incremental_ns=ns,z3_ns=s_ns,behavior_changed='',alert_difference=''))
  else:
   cand=b.copy();a=[r for r in cand if r//10==group];r=base+rng.randrange(10)
   if kind=='add':cand[r]=max(cand.values(),default=0)+1
   elif kind=='remove' and a:del cand[rng.choice(a)]
   elif kind=='replace' and a:
    q=rng.choice(a);p=cand.pop(q);cand[r]=p
   elif kind=='reorder' and len(a)>=2:
    q,r=rng.sample(a,2);cand[q],cand[r]=cand[r],cand[q]
   elif kind=='composite':
    # atomic replacement of source/alternative alarm and priority raise
    for q in (base+2,base+3,base+4,base+7):cand.pop(q,None)
    cand[base+rng.choice([2,3,4,7])]=max(cand.values(),default=0)+1
   t=time.perf_counter_ns();ok=d.incremental(b,cand);ns=time.perf_counter_ns()-t
   assert ok==d.full(cand,True)
   t=time.perf_counter_ns();sok=smt.update(cand,C);s_ns=time.perf_counter_ns()-t;assert ok==sok,(seed,i,kind)
   out=outcomes(cand);old=outcomes(b);chg=any(out[a]!=old[a] for a in out)
   delta=(out['alert']^old['alert']).bit_count()
   stats['proposed_behavior_change']+=chg
   if ok:
    b=cand;stats['accepted_behavior_change']+=chg;stats['accepted_alert_change']+=delta>0
    assert not out['missing'] and not out['hold'] and not (baseline['alert']&~out['alert'])
    distinct.add(tuple(sorted(b.items())))
   rows.append(dict(seed=seed,i=i,operation=kind,accepted=int(ok),candidate=json.dumps(sorted(cand.items())),incremental_ns=ns,z3_ns=s_ns,behavior_changed=int(chg),alert_difference=delta))
  stats[kind]+=1;stats[kind+'_accepted']+=ok
 endmetrics.append(dict(seed=seed,**accuracy(outcomes(b)['alert'])))
d.C=fullC;smt.close()
# Source reference vs labels, separate from certification contract.
for name,rs in [('frames',frames),('trace-summary',traceinfo),('raw',rows)]:
 with (P/(name+'.csv')).open('w',newline='') as f:
  w=csv.DictWriter(f,fieldnames=rs[0]);w.writeheader();w.writerows(rs)
(P/'sensor-mapping.json').write_text(json.dumps(maps,indent=2)+'\n')
timings={}
for op,rs in [('certify',[r for r in rows if r['operation']=='certify']),('updates',[r for r in rows if r['operation']!='certify'])]:
 timings[op]={m+'_median_us':st.median(r[m]/1000 for r in rs) for m in ('incremental_ns','z3_ns')}
summary=dict(source_commit='c6da0367df6cc5d2d51e6a37a0ea28c429521020',source_rules=len(rules),source_traces=len(truth),selected_rules=len(spec),selected_traces=len(traceinfo),frames=len(frames),unknown=sum(not x['known'] for x in frames),instant_evidence=sum(x['evidence'] for x in frames),mandatory_alert=sum(x['required'] for x in frames),annotation_positive=sum(x['label'] for x in frames),candidate_rules=len(G),initial_active=len(initial),safe_candidates=len(fullC),proposals=len(rows),mismatches=0,stats=dict(stats),distinct_accepted_configurations=len(distinct),baseline_labels=accuracy(baseline['alert']),final_labels=endmetrics,timings=timings)
(P/'summary.json').write_text(json.dumps(summary,indent=2)+'\n');print(json.dumps(summary,indent=2))

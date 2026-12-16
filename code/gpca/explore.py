"""Independent exhaustive exploration and randomized admission ablation."""
from generate_and_check import *
from collections import deque,Counter
from functools import cache
import random
def raw_safe(s):
    f,o,p=states[s]; v=outs[o]
    return (v.mode==2 or v.flow==0) and (p==1 or len(violations(frames[f],v))==0)
def sem_enabled(r,s):
    f,o,p=states[s]; return p==1 and rules[r-1][1](frames[f])
def sem_step(r,s):
    f,o,p=states[s]; out=rules[r-1][2]
    return sid[(f,oid[out],0)] if sem_enabled(r,s) and out is not None else s
@cache
def safe_rule(r):
    return all(raw_safe(sem_step(r,s)) for s in states if raw_safe(s) and sem_enabled(r,s))
def conf_key(a,p):return tuple(sorted(p.items()))
def choose(conf,s):
    xs=[(rank,r) for r,rank in conf if sem_enabled(r,s)]
    return max(xs)[1] if xs else None
@cache
def evaluate(conf):
    a={r for r,p in conf}; p=dict(conf)
    cert_ok=all(safe_rule(r) for r in a)
    struct_ok=len(set(p.values()))==len(a) and not any(r in a and q in a for r,q in K) and all(r not in a or q not in a or p[r]>p[q] for r,q in H)
    selected={s:choose(conf,s) for s in D}
    missing=sum(r is None for r in selected.values())
    response=sum(r is None or states[sem_step(r,s)][2]!=0 or not raw_safe(sem_step(r,s)) for s,r in selected.items())
    bad=sum(r is not None and not raw_safe(sem_step(r,s)) for s,r in selected.items())
    return cert_ok,struct_ok,missing,response,bad
casekeys=[tuple(sorted(c['rank'].items())) for c in cases]
keys=set(casekeys)
initconf=tuple(sorted(rank0.items()))
assert all(raw_safe(s)==(s in safe) for s in states)
assert all(safe_rule(r)==(r in safe_rules) for r in R)
# All distinct catalogue configurations, not a model of arbitrary rank magnitudes.
queue=deque((s,frozenset(C0),initconf) for s in initial)
seen=set(queue); counts=Counter(); duplicate_update_edges=0; witnesses={}
while queue:
 s,C,conf=queue.popleft()
 assert raw_safe(s) and all(safe_rule(r) for r in C)
 assert {r for r,_ in conf}<=C
 cert,struc,miss,resp,bad=evaluate(conf)
 assert cert and struc and miss==resp==bad==0
 def push(op,target):
  counts[op]+=1
  if target not in seen:seen.add(target);queue.append(target)
 for f in frames:push('Environment',(sid[(f,states[s][1],1)],C,conf))
 r=choose(conf,s)
 if r is not None:push('React',(sem_step(r,s),C,conf))
 for r in R-C:
  if safe_rule(r):push('Certify',(s,C|{r},conf))
 for target in keys:
  a={r for r,_ in target};cert,st,mi,re,ba=evaluate(target)
  if a<=C and cert and st and mi==re==0:
   push('UpdateRules',(s,C,target))
   duplicate_update_edges+=casekeys.count(target)-1
# Randomized proposal ablation, mutation around initial or random prior catalogue config.
# All active rules are checked semantically; no assumptions about missing/unsafe outputs.
counts_rand=Counter(); unique=set(); per_seed=[]
for seed in range(32):
 rng=random.Random(seed); sc=Counter()
 for _ in range(200):
  a=set(rng.choice(tuple(sorted(keys)))); a={r for r,p in a}
  mode=rng.randrange(5)
  if mode==0 and a:a.remove(rng.choice(sorted(a)))
  elif mode==1 and R-a:a.add(rng.choice(sorted(R-a)))
  elif mode==2:
   if a:a.remove(rng.choice(sorted(a)))
   if R-a:a.add(rng.choice(sorted(R-a)))
  elif mode==3:a^=set(rng.sample(sorted(R),rng.randint(2,4)))
  # mode 4 changes only relative priority; always generate injective permutation
  order=rng.sample(sorted(a),len(a)); conf=tuple(sorted((r,i+1) for i,r in enumerate(order)))
  unique.add(conf); cert,st,mi,re,ba=evaluate(conf)
  sc['proposals']+=1
  for label,accept in [('open',True),('safety_structure',cert and st),('plus_coverage',cert and st and mi==0),('full',cert and st and mi==0 and re==0)]:
   if accept:
    sc[label+'_accepted']+=1
    sc[label+'_with_missing']+=mi>0
    sc[label+'_with_response_failure']+=re>0
    sc[label+'_with_unsafe_output']+=ba>0
   else:sc[label+'_rejected']+=1
  if cert and st and mi==0 and re>0:sc['coverage_but_response_fail']+=1
 counts_rand.update(sc);per_seed.append(dict(seed=seed,**sc))
summary=dict(exhaustive={'states':len(seen),'transitions':sum(counts.values()),'by_event':dict(counts),'distinct_configuration_catalogue':len(keys),'reachable_configurations':len({c for s,ce,c in seen}),'certified_sets':len({ce for s,ce,c in seen}),'invariant_violations':0,'duplicate_case_id_edges':duplicate_update_edges,'case_id_transitions':sum(counts.values())+duplicate_update_edges},randomized=dict(seeds=32,proposals_per_seed=200,unique_candidates=len(unique),totals=dict(counts_rand),per_seed=per_seed))
(ROOT/'exploration-results.json').write_text(json.dumps(summary,indent=2)+'\n')
print(json.dumps({k:(v if k=='exhaustive' else {x:y for x,y in v.items() if x!='per_seed'}) for k,v in summary.items()},indent=2))

"""Independent direct finite verification of GPCA guards/actions, no mask cache."""
import time,random,csv,statistics as st,json
from pathlib import Path
from benchmark import gpca,mutate
import generate_and_check as g
ROOT=Path(__file__).resolve().parent
def safe(s):
    f,o,p=g.states[s]
    v=g.outs[o]
    return (v.mode==2 or v.flow==0) and (p or not g.violations(g.frames[f],v))
def enabled(r,s):
    f,o,p=g.states[s];return bool(p and g.rules[r-1][1](g.frames[f]))
def step(r,s):
    f,o,p=g.states[s];out=g.rules[r-1][2]
    return g.sid[(f,g.oid[out],0)] if enabled(r,s) and out is not None else s
def certify(r):
    return all(not(safe(s) and enabled(r,s)) or safe(step(r,s)) for s in g.states)
def full(b):
    if len(set(b.values()))!=len(b):return False
    if not all(certify(r) for r in b):return False
    if any(r in b and q in b for r,q in g.K):return False
    if any(r in b and q in b and b[r]<=b[q] for r,q in g.H):return False
    for s in g.states:
        if not (safe(s) and g.states[s][2]):continue
        r=max((r for r in b if enabled(r,s)),key=b.get,default=None)
        if r is None:return False
        t=step(r,s)
        if not safe(t) or g.states[t][2]:return False
    return True
d=gpca()
prep=[]
for _ in range(30):
    t=time.perf_counter_ns();cert={r for r in g.R if certify(r)};prep.append(time.perf_counter_ns()-t)
    assert cert==d.C
rows=[]
for seed in range(12):
    rng=random.Random(seed);old=d.initial.copy()
    for i in range(150):
        b=mutate(d,old,rng,1)
        order=['full-direct','incremental'];rng.shuffle(order)
        # Match random stream of benchmark.py's 3-item shuffling? Not necessary:
        # both algorithms receive identical proposals in this separate paired run.
        times={};decisions={}
        for name in order:
            t=time.perf_counter_ns();out=full(b) if name=='full-direct' else d.incremental(old,b)
            times[name]=time.perf_counter_ns()-t;decisions[name]=out
        assert len(set(decisions.values()))==1
        ok=decisions['full-direct']
        rows.append(dict(seed=seed,proposal=i,accepted=int(ok),**times))
        if ok:old=b
with (ROOT/'gpca-direct-raw.csv').open('w',newline='') as f:
    w=csv.DictWriter(f,fieldnames=rows[0]);w.writeheader();w.writerows(rows)
result={'proposals':len(rows),'accepted':sum(r['accepted'] for r in rows),'mismatches':0,
        'certificate_prepare_median_us':st.median(prep)/1000}
for subset,rr in [('all',rows),('accepted',[r for r in rows if r['accepted']]),('rejected',[r for r in rows if not r['accepted']])]:
    for name in ['full-direct','incremental']:
        t=sorted(r[name]/1000 for r in rr);result[f'{subset}_{name}_median_us']=st.median(t);result[f'{subset}_{name}_p95_us']=t[int(.95*(len(t)-1))]
(ROOT/'gpca-direct-summary.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps(result,indent=2))

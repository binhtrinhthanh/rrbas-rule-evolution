"""Finite admission: full semantic rechecking, cached full scan, incremental validation.
Synthetic instances model abstract reactive systems (not medical implementations).
"""
import random,time,json,csv,statistics as st,platform,sys
from dataclasses import dataclass
from pathlib import Path
from collections import defaultdict,Counter
ROOT=Path(__file__).resolve().parent
def mask(xs): return sum(1<<s for s in set(xs))
@dataclass
class Domain:
    name:str; n:int; guard:dict; unsafe:dict; fail:dict; D:int; K:set; H:set; initial:dict
    def __post_init__(self):
        self.C={r for r in self.guard if not self.unsafe[r]}
        self.edges=defaultdict(set)
        for r,q in self.K|self.H:
            self.edges[r].add((r,q));self.edges[q].add((r,q))
    def structural(self,b,changed=None):
        if changed is None: es=self.K|self.H
        else: es={e for r in changed for e in self.edges[r]}
        return all(not(r in b and q in b and (e in self.K or b[r]<=b[q])) for e in es for r,q in [e])
    def response(self,b,domain):
        remaining=domain
        for r in sorted(b,key=b.get,reverse=True):
            won=remaining & self.guard[r]
            if won & self.fail[r]:return False
            remaining^=won
            if not remaining:return True
        return not remaining
    def full(self,b,cached):
        if len(set(b.values()))!=len(b):return False
        if cached:
            if not b.keys()<=self.C:return False
        elif any(self.unsafe[r] for r in b):return False
        return self.structural(b) and self.response(b,self.D)
    def incremental(self,old,b):
        changed={r for r in old.keys()|b.keys() if old.get(r)!=b.get(r)}
        if len(set(b.values()))!=len(b) or any(r in b and r not in self.C for r in changed):return False
        if not self.structural(b,changed):return False
        affected=0
        for r in changed:affected |= self.guard[r]
        affected &= self.D
        # No selection or outcome outside this set can change.
        relevant={r:p for r,p in b.items() if self.guard[r]&affected}
        return self.response(relevant,affected)
    def oracle(self,b):
        if len(set(b.values()))!=len(b) or any(self.unsafe[r] for r in b): return False
        if any(r in b and q in b for r,q in self.K):return False
        if any(r in b and q in b and b[r]<=b[q] for r,q in self.H):return False
        # Independent state-by-state maximal enabled rule.
        scan=self.D
        while scan:
            bit=scan&-scan;scan-=bit
            w=max((r for r in b if self.guard[r]&bit),key=b.get,default=None)
            if w is None or self.fail[w]&bit:return False
        return True

def gpca():
    import generate_and_check as g
    return Domain('GPCA',len(g.states),{r:mask(s-1 for q,s in g.G if q==r) for r in g.R},
    {r:mask(s-1 for q,s in g.G if q==r and s in g.safe and g.T[r,s] not in g.safe) for r in g.R},
    {r:mask(s-1 for q,s in g.G if q==r and s in g.D and g.T[r,s] not in g.settled) for r in g.R},
    mask(s-1 for s in g.D),g.K,g.H,g.rank0)

def synthetic(groups,width):
    guard={};unsafe={};fail={};K=set();H=set();b={}
    for i in range(groups):
        base=6*i; allbits=((1<<width)-1)<<(i*width);half=((1<<(width//2))-1)<<(i*width)
        for j,m in enumerate([allbits,half,half,half,allbits,half]):
            r=base+j;guard[r]=m;unsafe[r]=m if j==3 else 0;fail[r]=m if j in (2,3) else 0
        b[base]=base+1;b[base+1]=base+2
        K|={(base,base+4),(base+4,base)}
        H.add((base+1,base+5))
    # Global overlapping rule: safe but fails response everywhere.
    r=6*groups; guard[r]=(1<<(groups*width))-1;unsafe[r]=0;fail[r]=guard[r]
    return Domain(f'synthetic-{groups}x{width}',groups*width,guard,unsafe,fail,(1<<(groups*width))-1,K,H,b)

def mutate(d,b,rng,bulk):
    x=b.copy(); rules=list(d.guard)
    for _ in range(bulk):
        op=rng.randrange(6)
        if op==0 and x: x.pop(rng.choice(list(x)))
        elif op==1:
            r=rng.choice(rules);x[r]=max(x.values(),default=0)+1
        elif op==2 and x:
            r=rng.choice(list(x));p=x.pop(r);q=rng.choice(rules)
            if q not in x:x[q]=p
        elif op==3 and len(x)>1:
            r,q=rng.sample(list(x),2);x[r],x[q]=x[q],x[r]
        elif op==4 and x:
            r=rng.choice(list(x));x[r]=max(x.values())+1
        elif op==5 and len(x)>1:
            r,q=rng.sample(list(x),2);x[r]=x[q]
    return x

def run(d,bulk,seeds,proposals,mode='random'):
    rows=[];checks=0
    assert d.full(d.initial,False)
    if d.n<5000:assert d.oracle(d.initial)
    for seed in range(seeds):
        rng=random.Random(seed);old=d.initial.copy()
        for i in range(proposals):
            if mode=='random': b=mutate(d,old,rng,bulk)
            elif mode=='valid-bulk':
                b=old.copy(); next_rank=max(b.values())+1
                for r in rng.sample(list(b),min(bulk,len(b))):
                    b[r]=next_rank;next_rank+=1
            else:
                b=old.copy(); r=max(d.guard)
                if r in b: b.pop(r)
                else: b[r]=max(b.values())+1 if i%3==1 else 0
            methods={'full-cert-scan':lambda:d.full(b,False),'full-cached':lambda:d.full(b,True),'incremental':lambda:d.incremental(old,b)}
            order=list(methods);rng.shuffle(order)
            vs={};ts={}
            for k in order:
                t=time.perf_counter_ns();vs[k]=methods[k]();ts[k]=time.perf_counter_ns()-t
            assert len(set(vs.values()))==1,(d.name,seed,i)
            oracle_ns=None
            if d.name=='GPCA' or (seed==0 and i<6 and d.n<=8192):
                t=time.perf_counter_ns(); oracle=d.oracle(b); oracle_ns=time.perf_counter_ns()-t
                assert oracle==vs['incremental'];checks+=1
            changed={r for r in old.keys()|b.keys() if old.get(r)!=b.get(r)}
            affected=0
            for r in changed:affected|=d.guard[r]
            rows.append(dict(instance=d.name,states=d.n,universe=len(d.guard),initial_active=len(d.initial),bulk=bulk,mode=mode,seed=seed,proposal=i,active=len(b),changed=len(changed),affected=(affected&d.D).bit_count(),accepted=int(vs['incremental']),oracle_ns=oracle_ns,**ts))
            if vs['incremental']:old=b
    return rows,checks

def summarize(rows):
    sets=defaultdict(list)
    for r in rows:sets[r['instance'],r['bulk'],r['mode']].append(r)
    results=[]
    for (name,bulk,mode),rs in sets.items():
        a=dict(instance=name,bulk=bulk,mode=mode,states=rs[0]['states'],universe=rs[0]['universe'],initial_active=rs[0]['initial_active'],proposals=len(rs),accepted=sum(r['accepted'] for r in rs),median_affected=st.median(r['affected'] for r in rs))
        for subset,rr in [('all',rs),('accepted',[r for r in rs if r['accepted']]),('rejected',[r for r in rs if not r['accepted']])]:
            if not rr:continue
            for method in ['full-cert-scan','full-cached','incremental']:
                t=sorted(r[method]/1000 for r in rr)
                a[f'{subset}_{method}_median_us']=round(st.median(t),3)
                a[f'{subset}_{method}_p95_us']=round(t[int(.95*(len(t)-1))],3)
            a[f'{subset}_speedup_cached']=round(a[f'{subset}_full-cached_median_us']/a[f'{subset}_incremental_median_us'],3)
        results.append(a)
    return results
if __name__=='__main__':
    rows=[];checks=0
    configs=[(gpca(),1,12,150,'random')]
    for groups,width in [(8,16),(32,16),(128,16),(512,16),(1024,32)]:
        d=synthetic(groups,width)
        configs.extend([(d,1,8,100,'random'),(d,max(2,groups//8),8,100,'random'),(d,max(2,groups//8),5,60,'valid-bulk'),(d,1,5,60,'global')])
    for width in [64,256,512]:
        configs.append((synthetic(128,width),1,5,100,'random'))
    for d,bulk,seeds,proposals,mode in configs:
        rs,c=run(d,bulk,seeds,proposals,mode);rows+=rs;checks+=c;print(d.name,bulk,mode,len(rs),c,flush=True)
    with (ROOT/'raw.csv').open('w',newline='') as f:
        w=csv.DictWriter(f,fieldnames=rows[0]);w.writeheader();w.writerows(rows)
    result=dict(environment=dict(python=sys.version,platform=platform.platform(),processor=platform.processor()),comparisons=len(rows),oracle_checks=checks,mismatches=0,summary=summarize(rows))
    (ROOT/'summary.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(result,indent=2))

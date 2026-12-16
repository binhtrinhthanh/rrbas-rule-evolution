"""ClassBench-ng archived IPv4 classifier, research-only abstract labels.
Exact SMT on a bounded rule catalogue; finite replay scaling on full archived set."""
import ipaddress,re,random,ctypes as c,time,csv,json,statistics as st,hashlib
from pathlib import Path
from collections import Counter
import numpy as np
from benchmark import Domain
from z3_validation import z,conj,disj
P=Path(__file__).resolve().parent
def parse(line):
 a,b,sp,dp,pr,fl=line.strip().lstrip('@').split('\t')[:6]
 a,b=ipaddress.ip_network(a,strict=False),ipaddress.ip_network(b,strict=False)
 lo,hi=map(int,sp.split(':'));dl,dh=map(int,dp.split(':'))
 pv,pm=(int(x,16) for x in pr.split('/'));fv,fm=(int(x,16) for x in fl.split('/'))
 return (int(a.network_address),int(a.netmask),int(b.network_address),int(b.netmask),lo,hi,dl,dh,pv,pm,fv,fm)
source=(P/'acl1_20000.txt').read_text().splitlines();rules=[parse(x) for x in source if x.strip()]
# Labels: 0 default, 1 TCP class, 2 UDP class. Local constraint: class only matching protocol.
# Mandatory TCP class for protocol 6 with destination ports 0..1023 (author-defined requirement).
# Source guards unmodified. One explicit fallback per abstract output requirement.
# Source candidates with a protocol mask not proving TCP/UDP use default class.
def label(r):
 return 1 if r[9]==255 and r[8]==6 else 2 if r[9]==255 and r[8]==17 else 0
def catalogue(n):
 g=rules[:n];allg=(0,0,0,0,0,65535,0,65535,0,0,0,0)
 req=(0,0,0,0,0,65535,0,1023,6,255,0,0)
 gs={i:r for i,r in enumerate(g)};act={i:label(r) for i,r in enumerate(g)}
 gs[n]=allg;act[n]=0;gs[n+1]=req;act[n+1]=1
 # Alternatives: duplicate source guard but different default label; deliberately unsafe all-protocol TCP classification.
 for i,r in enumerate(g):gs[n+2+i]=r;act[n+2+i]=0
 gs[2*n+2]=allg;act[2*n+2]=1
 # Source order first match, reserve highest priority for required class fallback.
 b={i:n-i for i in range(n)};b[n]=0;b[n+1]=n+1
 return gs,act,b
def bv(v,w):return f'(_ bv{v} {w})'
def guard(r):
 sa,sm,da,dm,sl,sh,dl,dh,pv,pm,fv,fm=r
 def m(a,x,y,w):return f'(= (bvand {a} {bv(y,w)}) {bv(x&y,w)})'
 def rg(a,l,h):return f'(and (bvuge {a} {bv(l,16)}) (bvule {a} {bv(h,16)}))'
 return conj([m('s',sa,sm,32),m('d',da,dm,32),rg('sp',sl,sh),rg('dp',dl,dh),m('pr',pv,pm,8),m('fl',fv,fm,16)])
class Exact:
 def __init__(self,gs,act,analytic=False):
  self.gs=gs;self.act=act;self.ctx=z.Z3_mk_context(cfg:=z.Z3_mk_config());z.Z3_del_config(cfg)
  self.base='(set-option :timeout 5000)\n'+'\n'.join(f'(declare-const {x} (_ BitVec {w}))' for x,w in [('s',32),('d',32),('sp',16),('dp',16),('pr',8),('fl',16)])+'\n'
  self.base+='\n'.join(f'(define-fun g{r} () Bool {guard(g)})' for r,g in gs.items())+'\n'
  self.base+='(define-fun req () Bool (and (= pr (_ bv6 8)) (bvule dp (_ bv1023 16))))\n'
  self.eval(self.base)
  self.C=set()
  for r in gs:
   a=act[r]
   if a==0 or (analytic and gs[r][9]==255 and gs[r][8]==(6 if a==1 else 17)) or (not analytic and self.query(f'(and g{r} (not (= pr {bv(6 if a==1 else 17,8)})))') is True):self.C.add(r)
 def eval(self,x):return z.Z3_eval_smtlib2_string(self.ctx,x.encode()).decode().strip()
 def query(self,x):
  a=self.eval('(push)(assert '+x+')(check-sat)(pop)')
  if a=='unknown':return None
  assert a in ('sat','unsat'),a
  return a=='unsat'
 def check(self,b,old=None):
  if len(set(b.values()))!=len(b) or not b.keys()<=self.C:return False
  # Ordered ite returns -1 if no enabled rule. Full bitvector domain.
  expr='(- 1)'
  for r in sorted(b,key=b.get):expr=f'(ite g{r} {self.act[r]} {expr})'
  bad=f'(let ((out {expr})) (or (= out (- 1)) (and req (not (= out 1)))))'
  if old is not None:
   changed=[r for r in old.keys()|b.keys() if old.get(r)!=b.get(r)]
   bad=conj([disj([f'g{r}' for r in changed]),bad])
  return self.query(bad)
 def close(self):z.Z3_del_context(self.ctx)
def mutate(b,gs,n,rng):
 x=b.copy();op=rng.choice(['add','remove','replace','reorder','composite'])
 if op=='add':x[rng.randrange(2*n+3)]=max(x.values(),default=0)+1
 elif op=='remove' and x:del x[rng.choice(list(x))]
 elif op=='replace' and x:
  r=rng.choice(list(x));rank=x.pop(r);x[rng.randrange(2*n+3)]=rank
 elif op=='reorder' and len(x)>1:
  r,q=rng.sample(list(x),2);x[r],x[q]=x[q],x[r]
 else:
  # target source-rule alternative and optionally adjust mandatory fallback rank
  r=rng.randrange(n);q=n+2+r;old=x.pop(r,None);x[q]=old if old is not None else max(x.values(),default=0)+1
  if rng.random()<.12 and n+1 in x:x[n+1]=0
 return op,x
def packets(n,seed=777):
 rng=random.Random(seed);xs=[]
 # Include all prefix/range/protocol masks using 3 witnesses per source guard.
 for r in rules[:n]:
  s,sm,d,dm,sl,sh,dl,dh,pv,pm,fv,fm=r
  for _ in range(3):
   xs.append((s| (rng.getrandbits(32)&~sm&0xffffffff),d|(rng.getrandbits(32)&~dm&0xffffffff),rng.randint(sl,sh),rng.randint(dl,dh),(pv&pm)|(rng.getrandbits(8)&~pm&255),(fv&fm)|(rng.getrandbits(16)&~fm&65535)))
 for i in range(max(1000,n)):
  xs.append((rng.getrandbits(32),rng.getrandbits(32),rng.randrange(65536),rng.randrange(65536),6 if i%2 else 17,rng.getrandbits(16)))
  xs.append((rng.getrandbits(32),rng.getrandbits(32),rng.randrange(65536),rng.randrange(1024),6,rng.getrandbits(16)))
 return np.array(xs,dtype=np.uint64)
def mkfinite(gs,act,b,x):
 def bits(v):return int.from_bytes(np.packbits(v,bitorder='little').tobytes(),'little')
 s,d,sp,dp,pr,fl=x.T;req=(pr==6)&(dp<=1023)
 G={};U={};F={}
 for i,r in gs.items():
  sa,sm,da,dm,sl,sh,dl,dh,pv,pm,fv,fm=r
  a=((s&sm)==(sa&sm))&((d&dm)==(da&dm))&(sp>=sl)&(sp<=sh)&(dp>=dl)&(dp<=dh)&((pr&pm)==(pv&pm))&((fl&fm)==(fv&fm))
  G[i]=bits(a);U[i]=bits(a&(pr!=(6 if act[i]==1 else 17))) if act[i] else 0
  F[i]=bits(a&req) if act[i]!=1 else 0
 return Domain('ClassBench',len(x),G,U,F,(1<<len(x))-1,set(),set(),b)
def outputs(d,act,b):
 rem=d.D;out=[0,0,0]
 for r in sorted(b,key=b.get,reverse=True):
  w=rem&d.guard[r];out[act[r]]|=w;rem^=w
 return out+[rem]
rows=[];results=[]
def tm(f):
 t=time.perf_counter_ns();a=f();return a,time.perf_counter_ns()-t
if __name__=="__main__":
 for n in (64,128,256,1024,len(rules)):
  gs,act,b=catalogue(n);x=packets(n);d=mkfinite(gs,act,b,x);assert d.full(b,True)
  ex=Exact(gs,act) if n<=256 else None
  if ex:
   (P/f'exact-{n}.smt2').write_text(ex.base);assert ex.check(b) is True; d.C=ex.C.copy()
  else:
   # Exact protocol mask implication, equivalent to certificate. No sample-derived safety.
   d.C={r for r,g in gs.items() if act[r]==0 or (g[9]==255 and g[8]==(6 if act[r]==1 else 17))}
   assert d.full(b,True)
  rs=[];cnt=Counter()
  for seed in range(8 if n<=256 else 12):
   rng=random.Random(seed+123);old=b.copy()
   for j in range(50 if ex else 100):
    op,cand=mutate(old,gs,n,rng)
    a,t=tm(lambda:d.incremental(old,cand));f,tf=tm(lambda:d.full(cand,True));assert a==f
    e=ei=None;te=ti=None
    if ex:
     e,te=tm(lambda:ex.check(cand));ei,ti=tm(lambda:ex.check(cand,old));assert e==ei
     if e is None:cnt['unknown']+=1
     else:
      cnt['exact_decisive']+=1;cnt['sample_disagreement']+=a!=e
      # sampled acceptance is not exact guarantee
      assert not(e and not a)
     accept=(e is True)
    else:accept=a
    before=outputs(d,act,old);after=outputs(d,act,cand)
    ch=before!=after
    if accept:cnt['accepted']+=1;cnt['behavior_changed']+=ch;old=cand
    cnt['proposals']+=1
    rs.append(dict(n=n,seed=seed,trial=j,operation=op,sample_accept=int(a),exact_accept=e,accepted=int(accept),changed=int(ch),incremental_ns=t,full_ns=tf,z3_full_ns=te,z3_incremental_ns=ti))
  if ex:ex.close()
  rows+=rs
  result=dict(source_rules=n,candidate_rules=len(gs),states=len(x),**cnt)
  for k in ('incremental_ns','full_ns','z3_full_ns','z3_incremental_ns'):
   vals=[r[k]/1000 for r in rs if r[k] is not None]
   if vals:result[k+'_median_us']=st.median(vals)
  results.append(result);print(result,flush=True)
 with (P/'raw.csv').open('w',newline='') as f:w=csv.DictWriter(f,fieldnames=rows[0]);w.writeheader();w.writerows(rows)
 (P/'summary.json').write_text(json.dumps(dict(source_commit='58ddc8037f01bdf8c64d395ca3ba94260153ad03',source_sha256=hashlib.sha256((P/'acl1_20000.txt').read_bytes()).hexdigest(),source_count=len(rules),results=results),indent=2)+'\n')

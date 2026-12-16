"""Z3 4.13.3 actual SMT solver via native C API. Research abstraction only."""
import ctypes as c, csv, json, random, time, statistics as st
from pathlib import Path
from collections import Counter,defaultdict
from benchmark import gpca,synthetic,mutate
ROOT=Path(__file__).resolve().parent
z=c.CDLL('libz3.so.4')
for name,args,rest in [('Z3_mk_config',[],c.c_void_p),('Z3_mk_context',[c.c_void_p],c.c_void_p),('Z3_del_config',[c.c_void_p],None),('Z3_eval_smtlib2_string',[c.c_void_p,c.c_char_p],c.c_char_p),('Z3_del_context',[c.c_void_p],None),('Z3_get_full_version',[],c.c_char_p)]:
 f=getattr(z,name);f.argtypes=args;f.restype=rest
def disj(xs):return '(or '+' '.join(xs)+')' if xs else 'false'
def conj(xs):return '(and '+' '.join(xs)+')' if xs else 'true'
def interval(lo,hi):return f'(and (<= {lo} s) (< s {hi}))'
def members(xs):
 xs=sorted(xs);ranges=[]
 for x in xs:
  if ranges and x==ranges[-1][1]:ranges[-1][1]+=1
  else:ranges.append([x,x+1])
 return disj([f'(= s {a})' if b==a+1 else interval(a,b) for a,b in ranges])
class SMT:
 def __init__(self,d,sem):
  self.d=d;self.ids=sorted(d.guard);self.ctx=z.Z3_mk_context(cfg:=z.Z3_mk_config());z.Z3_del_config(cfg)
  lines=['(set-option :timeout 10000)','(declare-const s Int)',f'(assert {interval(0,d.n)})','(declare-const m Int)']
  for r in self.ids:
   e,u,f=sem[r]
   lines += [f'(declare-const p{r} Int)',f'(declare-const c{r} Bool)',f'(define-fun e{r} () Bool {e})',f'(define-fun u{r} () Bool {u})',f'(define-fun f{r} () Bool {f})',f'(define-fun a{r} () Bool (>= p{r} 0))',f'(define-fun v{r} () Bool (and a{r} e{r}))']
  req=sem['D']
  structural=[f'(and a{r} a{q})' for r,q in sorted(d.K)]+[f'(and a{r} a{q} (<= p{r} p{q}))' for r,q in sorted(d.H)]
  structural += ['(not (distinct '+' '.join(f'(ite a{r} p{r} (- {i+1}))' for i,r in enumerate(self.ids))+'))']
  cert=[f'(and a{r} (or (not c{r}) u{r}))' for r in self.ids]
  any_enabled=disj([f'v{r}' for r in self.ids])
  max_constraints=conj([f'(=> v{r} (>= m p{r}))' for r in self.ids])
  bad_resp=disj([f'(and v{r} (= m p{r}) f{r})' for r in self.ids if sem[r][2]!='false'])
  # Existence of a failing highest-priority enabled rule. Ties separately invalid.
  bad=disj(structural+cert+[f'(and {req} (or (not {any_enabled}) (and {max_constraints} {bad_resp})))'])
  lines.append(f'(define-fun bad () Bool {bad})')
  self.base='\n'.join(lines)+'\n';self.eval(self.base)
 def eval(self,cmd):
  result=z.Z3_eval_smtlib2_string(self.ctx,cmd.encode()).decode().strip()
  if 'error' in result.lower():raise RuntimeError(result)
  return result
 def query(self,pred):
  result=self.eval('(push)\n(assert '+pred+')\n(check-sat)\n(pop)')
  if result not in ('sat','unsat'):raise RuntimeError(result)
  return result=='unsat'
 def update(self,b,C):
  f=[f'(= p{r} {b[r] if r in b else "(- 1)"})' for r in self.ids]
  f+=[f'c{r}' if r in C else f'(not c{r})' for r in self.ids]
  return self.query(conj(f+['bad']))
 def certify(self,rs,C):
  if not rs or rs&C:return False
  return self.query(disj([f'u{r}' for r in sorted(rs)]))
 def close(self):z.Z3_del_context(self.ctx)
def gpca_sem():
 import generate_and_check as g
 def safe(s):
  f,o,p=g.states[s];v=g.outs[o]
  return (v.mode==2 or v.flow==0) and (p or not g.violations(g.frames[f],v))
 def en(r,s):
  f,o,p=g.states[s];return p and g.rules[r-1][1](g.frames[f])
 def step(r,s):
  f,o,p=g.states[s];out=g.rules[r-1][2]
  return g.sid[(f,g.oid[out],0)] if en(r,s) and out is not None else s
 sem={}
 for r in sorted(g.R):
  sem[r]=(members(s-1 for s in g.states if en(r,s)),members(s-1 for s in g.states if safe(s) and en(r,s) and not safe(step(r,s))),members(s-1 for s in g.states if en(r,s) and (not safe(step(r,s)) or g.states[step(r,s)][2])))
 sem['D']=members(s-1 for s in g.states if safe(s) and g.states[s][2])
 def certify(rs,C):
  return bool(rs) and not rs&C and all(not(safe(s) and en(r,s)) or safe(step(r,s)) for r in rs for s in g.states)
 return sem,certify,set(g.C0)
def synth_sem(groups,width):
 sem={}
 for i in range(groups):
  lo=i*width;whole=interval(lo,lo+width);half=interval(lo,lo+width//2)
  for j in range(6):sem[6*i+j]=(whole if j in (0,4) else half,half if j==3 else 'false',half if j in (2,3) else 'false')
 sem[6*groups]=('true','false','true');sem['D']='true'
 return sem,lambda rs,C:bool(rs) and not rs&C and all(r==6*groups or r%6!=3 for r in rs),{6*i+j for i in range(groups) for j in (0,1)}
def timed(f):
 t=time.perf_counter_ns();v=f();return v,time.perf_counter_ns()-t
def run(d,sem,certify,C0,seeds,n):
 smt,tsetup=timed(lambda:SMT(d,sem))
 (ROOT/(d.name+'-base.smt2')).write_text(smt.base)
 full_C=set(d.C);assert smt.update(d.initial,C0)
 rows=[];counts=Counter()
 for seed in range(seeds):
  rng=random.Random(seed);old=d.initial.copy();C=C0.copy();d.C=C
  for i in range(n):
   iscert=(i%4==0)
   if iscert:
    # Mostly previously uncertified candidates; include invalid reuse/empty batch deliberately.
    available=sorted(d.guard.keys()-C)
    if available and rng.random()<0.85: rs=set(rng.sample(available,min(len(available),rng.choice([1,1,2,3]))))
    else: rs=set(rng.sample(sorted(d.guard),rng.choice([0,1,2])))
    methods={'z3':lambda:smt.certify(rs,C),'proposed':lambda:certify(rs,C)}
   else:
    b=mutate(d,old,rng,1 if rng.random()<.85 else 3)
    methods={'z3':lambda:smt.update(b,C),'proposed':lambda:d.incremental(old,b)}
   order=list(methods);rng.shuffle(order);vs={};ts={}
   for k in order:vs[k],ts[k]=timed(methods[k])
   assert len(set(vs.values()))==1,(d.name,seed,i,rs if iscert else b,vs)
   ok=vs['z3'];counts['certify' if iscert else 'update',ok]+=1
   rows.append(dict(instance=d.name,seed=seed,trial=i,operation='certify' if iscert else 'update',accepted=int(ok),certified_before=len(C),candidate=json.dumps(sorted(rs) if iscert else sorted(b.items())),**ts))
   if ok:
    if iscert:C.update(rs);assert C<=full_C
    else:old=b
  assert smt.update(old,C)
 d.C=full_C;smt.close()
 print(d.name,len(rows),dict(counts),flush=True)
 return rows,tsetup
if __name__=='__main__':
 rows=[];setups={}
 d=gpca();s,cert,C=gpca_sem()
 for d,s,cert,C,nseed,n in [(d,s,cert,C,16,200),*( (synthetic(groups,16),*synth_sem(groups,16),4,100) for groups in (8,32))]:
  r,t=run(d,s,cert,C,nseed,n);rows+=r;setups[d.name]=t
 with (ROOT/'external-raw.csv').open('w',newline='') as f:
  w=csv.DictWriter(f,fieldnames=rows[0]);w.writeheader();w.writerows(rows)
 out=[]
 for key in sorted({(r['instance'],r['operation']) for r in rows}):
  a=[r for r in rows if (r['instance'],r['operation'])==key]
  o=dict(instance=key[0],operation=key[1],n=len(a),accepted=sum(r['accepted'] for r in a))
  for m in ('z3','proposed'):
   v=sorted(r[m]/1000 for r in a);o[m+'_median_us']=st.median(v);o[m+'_p95_us']=v[int(.95*(len(v)-1))]
  out.append(o)
 result=dict(z3=z.Z3_get_full_version().decode(),total=len(rows),mismatches=0,setup_ns=setups,summary=out)
 (ROOT/'external-summary.json').write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result,indent=2))

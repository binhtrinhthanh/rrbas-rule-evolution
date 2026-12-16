from run import *
rows=[];summ=[]
for n in (1024,len(rules)):
 gs,act,b=catalogue(n);x=packets(n);d=mkfinite(gs,act,b,x)
 ex=Exact(gs,act,analytic=True);d.C=ex.C.copy()
 assert ex.check(b) is True
 print('initial',n,flush=True)
 (P/f'exact-{n}.smt2').write_text(ex.base)
 counts=Counter()
 for seed in range(4):
  rng=random.Random(777+seed);old=b.copy()
  for j in range(30):
   op,cand=mutate(old,gs,n,rng)
   a,ta=tm(lambda:d.incremental(old,cand))
   e,te=tm(lambda:ex.check(cand));ei,ti=tm(lambda:ex.check(cand,old))
   if e is not None and ei is not None:assert e==ei
   else:counts['unknown']+=1
   if e is not None:
    counts['decisive']+=1;counts['sample_disagreement']+=a!=e
   if e is True and ei is True:old=cand;counts['accepted']+=1
   counts['proposals']+=1
   rows.append(dict(n=n,seed=seed,trial=j,kind=op,sampled=a,full=e,incremental=ei,sample_ns=ta,full_ns=te,incremental_ns=ti))
 # Directed negative controls from initial: remove universal fallback, remove mandatory fallback,
 # add unsafe classifier; positive control: remove one source rule.
 cases=[('remove-default',{r:p for r,p in b.items() if r!=n},False),('remove-required',{r:p for r,p in b.items() if r!=n+1},False),('unsafe-label',dict(b,**{})|{2*n+2:n+2},False),('remove-source',{r:p for r,p in b.items() if r!=0},True)]
 for name,cand,expected in cases:
  e=ex.check(cand);ei=ex.check(cand,b);assert e==ei==expected,(n,name,e,ei)
 counts['controls']=len(cases);ex.close();summ.append(dict(n=n,**counts));print(n,dict(counts),flush=True)
with (P/'large-exact-raw.csv').open('w',newline='') as f:w=csv.DictWriter(f,fieldnames=rows[0]);w.writeheader();w.writerows(rows)
(P/'large-exact-summary.json').write_text(json.dumps(summ,indent=2)+'\n')

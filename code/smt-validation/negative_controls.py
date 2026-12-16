"""Seven isolated omitted-condition negative controls in 32 groups."""
import csv,json
from pathlib import Path
from collections import Counter
from z3_validation import SMT,synth_sem,synthetic,conj
P=Path(__file__).resolve().parent
d=synthetic(32,16);sem,cert,C0=synth_sem(32,16);z=SMT(d,sem)
C=set(d.C);old=d.initial.copy()
def predicates(b,certset):
 a=set(b)
 coverage=0
 for r in b:coverage|=d.guard[r]
 # Evaluate response only where a selected rule exists, separating coverage.
 remaining=d.D;bad=0
 for r in sorted(b,key=b.get,reverse=True):
  won=remaining&d.guard[r];bad|=won&d.fail[r];remaining^=won
 return dict(membership=a<=certset,injectivity=len(set(b.values()))==len(b),incompatibility=not any(r in a and q in a for r,q in d.K),precedence=all(r not in a or q not in a or b[r]>b[q] for r,q in d.H),coverage=not(d.D&~coverage),response=not bad)
rows=[]
for i in range(32):
 r=6*i
 for typ in ('membership','injectivity','incompatibility','precedence','coverage','response'):
  b=old.copy();cs=C.copy()
  if typ=='membership':b[r+5]=0;cs.remove(r+5)
  elif typ=='injectivity':b[r+5]=b[r]
  elif typ=='incompatibility':b[r+4]=max(b.values())+1
  elif typ=='precedence':b[r+5]=max(b.values())+1
  elif typ=='coverage':del b[r]
  elif typ=='response':b[r+2]=max(b.values())+1
  pred=predicates(b,cs);failed=[k for k,v in pred.items() if not v]
  assert failed==[typ],(i,typ,failed)
  mutant_accept=all(v for k,v in pred.items() if k!=typ)
  assert mutant_accept
  d.C=cs
  proposed=d.incremental(old,b);oracle=z.update(b,cs)
  assert proposed==oracle==False
  rows.append(dict(group=i,omitted_condition=typ,original_accept=0,mutant_accept=int(mutant_accept),z3_accept=int(oracle),candidate=json.dumps(sorted(b.items()))))
 # Unsafe rule is not in C, but if semantic check is omitted it can be certified.
 bad={r+3};mutant_accept=bool(bad) and not bad&C;assert mutant_accept;assert not cert(bad,C) and not z.certify(bad,C)
 rows.append(dict(group=i,omitted_condition='local_safety_certification',original_accept=0,mutant_accept=int(mutant_accept),z3_accept=0,candidate=json.dumps(sorted(bad))))
z.close()
with (P/'negative-controls.csv').open('w',newline='') as f:
 w=csv.DictWriter(f,fieldnames=rows[0]);w.writeheader();w.writerows(rows)
out=dict(total=len(rows),detected=sum(r['original_accept']==0 and r['mutant_accept']==1 and r['z3_accept']==0 for r in rows),by_omission=dict(Counter(r['omitted_condition'] for r in rows)))
(P/'negative-summary.json').write_text(json.dumps(out,indent=2)+'\n');print(json.dumps(out,indent=2))

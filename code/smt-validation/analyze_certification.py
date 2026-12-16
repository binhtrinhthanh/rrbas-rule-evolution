import csv,json,statistics as st
from collections import defaultdict
from pathlib import Path
P=Path(__file__).resolve().parent
rows=list(csv.DictReader((P/'external-raw.csv').open()))
certified={};groups=defaultdict(list)
for r in rows:
 name=r['instance'];key=name,r['seed']
 if key not in certified:
  certified[key]=set(range(1,7)) if name=='GPCA' else {6*i+j for i in range(int(name.split('-')[1].split('x')[0])) for j in (0,1)}
 C=certified[key]
 assert len(C)==int(r['certified_before'])
 if r['operation']=='certify':
  rs=set(json.loads(r['candidate']))
  kind='eligible' if rs and not rs&C else 'invalid-request'
  groups[name,kind].append(r)
  if int(r['accepted']):C.update(rs)
 elif int(r['accepted']):
  assert {r for r,p in json.loads(r['candidate'])}<=C
out=[]
for (name,kind),rs in groups.items():
 x=dict(instance=name,kind=kind,total=len(rs),accepted=sum(int(r['accepted']) for r in rs))
 for m in ('proposed','z3'):
  v=sorted(int(r[m])/1000 for r in rs)
  x[m+'_median_us']=st.median(v);x[m+'_p95_us']=v[int(.95*(len(v)-1))]
 out.append(x)
(P/'certification-analysis.json').write_text(json.dumps(out,indent=2)+'\n')
print(json.dumps(out,indent=2))

import csv,json,statistics as st,random
from collections import defaultdict
from pathlib import Path
p=Path(__file__).resolve().parent
rows=list(csv.DictReader((p/'raw.csv').open()))
groups=defaultdict(list)
for r in rows:groups[r['instance'],r['mode'],int(r['bulk'])].append(r)
out=[]
for (name,mode,bulk),rs in groups.items():
    seeds=defaultdict(list)
    for r in rs: seeds[int(r['seed'])].append(r)
    ratios=[st.median(int(r['full-cached']) for r in a)/st.median(int(r['incremental']) for r in a) for a in seeds.values()]
    rng=random.Random(851);boot=sorted(st.median(rng.choices(ratios,k=len(ratios))) for _ in range(10000))
    out.append(dict(instance=name,mode=mode,bulk=bulk,seed_count=len(ratios),seed_median_speedup=st.median(ratios),bootstrap_95=[boot[249],boot[9749]],per_seed_speedup=ratios,no_op=sum(int(r['changed'])==0 for r in rs)))
(p/'seed-analysis.json').write_text(json.dumps(out,indent=2)+'\n')

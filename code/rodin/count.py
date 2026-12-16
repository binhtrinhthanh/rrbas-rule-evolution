from pathlib import Path
import sys
import xml.etree.ElementTree as ET
from collections import Counter

for directory in sys.argv[1:]:
    print(directory)
    total = Counter()
    for bpo in sorted(Path(directory).glob('*.bpo')):
        ids = [x.attrib['name'] for x in ET.parse(bpo).getroot() if x.tag.endswith('.poSequent')]
        bps = bpo.with_suffix('.bps')
        statuses = {x.get('name'): x for x in ET.parse(bps).getroot()} if bps.exists() else {}
        counts = Counter()
        for ident in ids:
            s = statuses.get(ident)
            if s is None or int(s.get('org.eventb.core.confidence', '0')) < 1000 or s.get('org.eventb.core.psBroken') == 'true':
                counts['pending'] += 1
            else:
                counts['interactive' if s.get('org.eventb.core.psManual') == 'true' else 'automatic'] += 1
        total.update(counts)
        print(bpo.stem, len(ids), dict(counts), dict(Counter(key.split('/')[0] for key in ids)))
    print('total',sum(total.values()),dict(total))

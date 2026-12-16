#!/bin/bash
set -euo pipefail
base="$(cd "$(dirname "$0")" && pwd)"
cd "$base"
archive=rodin-complete.tgz
if [ "$(stat -c %s rodin-recovered.tgz 2>/dev/null || true)" = 104110556 ]; then archive=rodin-recovered.tgz; fi
printf "%s  %s\n" 1a364de4833bab665e7827449a06048c914fb62eda6694710eec36a9481f157d "$archive" | sha256sum -c -
launcher="$(find rodin/plugins -maxdepth 1 -name 'org.eclipse.equinox.launcher_*.jar' | head -1)"
cp=$(find rodin/plugins -maxdepth 1 -name '*.jar' -printf '%p:' | sed 's/:$//')
java -jar ecj.jar -11 -cp "$cp" -d batch/bin batch/src/batch/Build.java
python - <<'END'
from pathlib import Path
import zipfile
with zipfile.ZipFile('batch/rrb-batch.jar','w') as z:
    z.write('batch/MANIFEST.MF','META-INF/MANIFEST.MF')
    z.write('batch/plugin.xml','plugin.xml')
    for p in Path('batch/bin').rglob('*.class'):
        z.write(p,p.relative_to('batch/bin'))
END
if [ ! -d batch/configuration ]; then cp -a rodin/configuration batch/configuration; fi
info=batch/configuration/org.eclipse.equinox.simpleconfigurator/bundles.info
if ! rg -q '^batch.rrb,' "$info"; then
    printf '\nbatch.rrb,1.0.0,file:%s/batch/rrb-batch.jar,4,false\n' "$base" >> "$info"
fi
java -Drrb.noAuto="${RRB_NO_AUTO:-false}" -Djava.awt.headless=true -jar "$launcher" -install "$base/rodin" -configuration "$base/batch/configuration" -data "${RRB_WS:-$base/ws}" -clean -nosplash -consoleLog -application batch.rrb.build "$@"

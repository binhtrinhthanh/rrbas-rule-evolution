from pathlib import Path
import json
j=json.loads(Path('results.json').read_text())
safe=set(j['semantically_safe_rules'])
# Admission classifications were checked against the direct B predicates.
# Static eligibility excludes only structural, coverage and response failures;
# membership in certified is tested dynamically.
eligible={i for i,c in enumerate(j['cases'],1) if c['outcome'] in ('accepted','certification-or-priority')}
st=lambda x:'{'+','.join(map(str,sorted(x)))+'}'
s=Path('GPCADynamic.mch').read_text().replace('MACHINE GPCADynamic','MACHINE GPCADynamicCached',1).replace('candRank,caseCertified\n','candRank,caseCertified,certifiable,eligibleConfigurations\n',1)
a=s.index('\nASSERTIONS\n')
s=s[:a]+f' &\n certifiable = {st(safe)} & eligibleConfigurations = {st(eligible)}'+s[a:]
idx=s.index('\nVARIABLES ')
checks=(
 'certifiable = {r|r:RULE & !(s).(s:SafeStates & r|->s:guard => step(r|->s):SafeStates)};\n'
 'eligibleConfigurations = {i|i:CANDIDATE_IDS & candRank(i):candRules(i)>->NATURAL & candRules(i)*candRules(i)/\\K={} & '
 '!(r,q).(r:candRules(i) & q:candRules(i) & r|->q:H => candRank(i)(r)>candRank(i)(q)) & '
 '!(s).(s:D => #(r).(r:candRules(i) & r|->s:guard)) & '
 '!(d,s).(d:requirements & s:Pre(d)/\\SafeStates => #(r).(r:candRules(i) & r|->s:guard & step(r|->s):Post(d) & '
 '!(q).(q:candRules(i) & q/=r & q|->s:guard => candRank(i)(r)>candRank(i)(q))))}')
s=s[:idx]+';\n'+checks+s[idx:]
s=s.replace('Certify(r) = PRE r:RULE-certified & !(s).(s:SafeStates & r|->s:guard => step(r|->s):SafeStates)', 'Certify(r) = PRE r:certifiable-certified')
start=s.index('UpdateRules(i) = PRE ')
end=s.index(' THEN rules:=',start)
s=s[:start]+'UpdateRules(i) = PRE i:eligibleConfigurations & candRules(i)<:certified'+s[end:]
Path('GPCADynamicCached.mch').write_text(s)

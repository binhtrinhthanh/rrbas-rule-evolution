"""Source-derived finite GPCA research abstraction, not a device implementation."""
from pathlib import Path
import itertools as it, json, csv
from prior_fixture import INPUTS, OUTPUTS, Output, violations
ROOT=Path(__file__).resolve().parent
frames={i+1:x for i,x in enumerate(INPUTS) if any(not violations(x,o) for o in OUTPUTS)}
outs={i+1:x for i,x in enumerate(OUTPUTS)}
oid={o:i for i,o in outs.items()}
states={i+1:v for i,v in enumerate(it.product(frames,outs,(0,1)))}
sid={v:i for i,v in states.items()}
struct_ok=lambda o:o.mode==2 or o.flow==0
safe={s for s,(f,o,p) in states.items() if struct_ok(outs[o]) and (p or not violations(frames[f],outs[o]))}
D={s for s,(f,o,p) in states.items() if s in safe and p}
settled={s for s,(f,o,p) in states.items() if s in safe and not p}
# Six baseline rules plus safe variants, uncertified hold rule and unsafe action.
def on(f):return f.on
def normal(f):return f.on and f.configured and f.alarm==0
rules=[
 ('off',lambda f:not f.on,Output(0,0)),
 ('idle',lambda f:f.on and not f.configured and f.alarm!=3,Output(1,0)),
 ('stop',lambda f:f.on and f.configured and f.alarm==4,Output(2,0)),
 ('kvo',lambda f:f.on and f.configured and f.alarm==3,Output(2,1)),
 ('normal',lambda f:normal(f) and not f.alternate,Output(2,2)),
 ('alternate',lambda f:normal(f) and f.alternate,Output(2,2)),
 ('normal-low',lambda f:normal(f) and not f.alternate,Output(2,1)),
 ('hold-normal',lambda f:normal(f),None),
 ('combined-normal',normal,Output(2,2)),
 ('unsafe-idle',lambda f:f.on and not f.configured and f.alarm!=3,Output(1,1)),
 ('alternate-low',lambda f:normal(f) and f.alternate,Output(2,1)),
 ('combined-low',normal,Output(2,1)),
]
rule_ids={name:i+1 for i,(name,_,_) in enumerate(rules)}
R=set(range(1,len(rules)+1))
G={(r,s) for r,(_,g,o) in enumerate(rules,1) for s,(f,_,p) in states.items() if p and g(frames[f])}
# Action semantics are explicitly defined even off-guard: identity.
T={(r,s):sid[(f,oid[o],0)] if (r,s) in G and o is not None else s
   for r,(_,g,o) in enumerate(rules,1) for s,(f,_,p) in states.items()}
E={(s,sid[(f2,o,1)]) for s,(f,o,p) in states.items() for f2 in frames}
C0=set(range(1,7)); R0=C0.copy(); rank0={r:r for r in R0}
initial={sid[(next(iter(frames)),oid[Output(0,0)],1)]}
K={(r,c) for r in (5,6,7,11) for c in (9,12)};K|={(c,r) for r,c in list(K)}
H={(3,8),(4,8)} # disjoint domains; illustrates explicit mandatory precedence
cert=lambda r:all(T[r,s] in safe for rr,s in G if rr==r and s in safe)
safe_rules={r for r in R if cert(r)}
assert C0<=safe_rules
assert 8 in safe_rules and 10 not in safe_rules and 7 not in C0
assert all(t in safe for s,t in E if s in safe)
def select(active,ranking,s):
    enabled=[r for r in active if (r,s) in G]
    return max(enabled,key=ranking.__getitem__,default=None)
def check(active,ranking,C):
    if not active<=C or set(ranking)!=active or len(set(ranking.values()))!=len(active):return 'certification-or-priority'
    if any((r,q) in K for r in active for q in active) or any(r in active and q in active and ranking[r]<=ranking[q] for r,q in H):return 'structure'
    if any(select(active,ranking,s) is None for s in D):return 'coverage'
    if any(T[select(active,ranking,s),s] not in settled for s in D):return 'response'
    return 'accepted'
assert check(R0,rank0,C0)=='accepted'
# Independent enumeration of candidate configuration membership, given the stated range of permutations.
allcert=C0|{7,8,9,11,12}; assert allcert==safe_rules
cases=[]
def case(name,active,rank,C,expected):
    reason=check(active,rank,C); assert reason==expected,(name,reason,expected)
    cases.append(dict(name=name,active=sorted(active),rank=rank,certified=sorted(C),outcome=reason))
def ranking(a,overrides=None):
    d={r:r for r in a}; d.update(overrides or {}); return d
case('initial',R0,rank0,C0,'accepted')
case('uncertified normal variant',R0|{7},ranking(R0|{7}),C0,'certification-or-priority')
case('newly certified overlapping variant',R0|{7},ranking(R0|{7}),allcert,'accepted')
a=R0|{7}; hi=ranking(a); lo=ranking(a,{5:7,7:5})
case('reorder two safe overlapping rules',a,lo,allcert,'accepted')
changed=[s for s in D if T[select(a,hi,s),s]!=T[select(a,lo,s),s]]
assert changed and all(T[select(a,hi,s),s] in settled and T[select(a,lo,s),s] in settled for s in changed)
a=R0|{8}
case('hold rule outranks required response',a,ranking(a,{3:11,4:10}),allcert,'response')
case('hold rule below normal rules',a,ranking(a,{8:1,1:8,3:11,4:10}),allcert,'accepted')
case('delete normal branch first',R0-{5},ranking(R0-{5}),allcert,'coverage')
case('add merged rule first',R0|{9},ranking(R0|{9}),allcert,'structure')
case('atomic merge',R0-{5,6}|{9},ranking(R0-{5,6}|{9}),allcert,'accepted')
# Include all explicit data and guard/action semantics in an independent B consistency model.
def st(x): return '{'+','.join(map(str,sorted(x)))+'}' if x else '{}'
def rel(x):return '{'+','.join(f'{a}|->{b}' for a,b in sorted(x))+'}' if x else '{}'
def fun(x):return rel(x.items())
def tern(x):return '{'+','.join(f'({r}|->{s})|->{t}' for (r,s),t in sorted(x.items()))+'}'
def bset(a):return st(a)
# The source predicates are encoded as finite frame/output tables for independent checks.
valid={(f,o) for f in frames for o in outs if not violations(frames[f],outs[o])}
structural={o for o,x in outs.items() if struct_ok(x)}
frameof={s:f for s,(f,o,p) in states.items()}
outof={s:o for s,(f,o,p) in states.items()}
pending={s for s,(f,o,p) in states.items() if p}
# Avoid a massive environmental edge listing: define via comprehensions on the explicit state projections.
lines=['MACHINE GPCAContracts',
       'CONSTANTS STATE,RULE,FRAME,OUT,frameOf,outOf,pending,valid,structural,SafeStates,InitialStates,guard,step,env,C0,R0,rank0,K,H,D,requirements,Pre,Post',
       'PROPERTIES',
       f'STATE = 1..{len(states)} & RULE = 1..{len(rules)} & FRAME = {st(frames)} & OUT = 1..{len(outs)} &',
       f'frameOf = {fun(frameof)} & outOf = {fun(outof)} & pending = {st(pending)} &',
       f'valid = {rel(valid)} & structural = {st(structural)} &',
       'SafeStates = {s|s:STATE & outOf(s):structural & (s:pending or frameOf(s)|->outOf(s):valid)} &',
       f'InitialStates = {st(initial)} & guard = {rel(G)} & step = {tern(T)} &',
       'env = {s,t|s:STATE & t:pending & outOf(s)=outOf(t)} &',
       f'C0 = {st(C0)} & R0 = {st(R0)} & rank0 = {fun(rank0)} & K = {rel(K)} & H = {rel(H)} &',
       'D = SafeStates /\\ pending & requirements = {1} & Pre = {1|->D} & Post = {1|->(SafeStates-pending)}',
       'ASSERTIONS',
       'SafeStates <: STATE & InitialStates <: SafeStates & InitialStates /= {};',
       'guard : RULE <-> STATE & step : (RULE*STATE) --> STATE;',
       'env : STATE <-> STATE & env[SafeStates] <: SafeStates;',
       'C0 <: RULE & !(r,s).(r:C0 & s:SafeStates & r|->s:guard => step(r|->s):SafeStates);',
       'R0 <: C0 & rank0 : R0 >-> NATURAL;',
       'K : RULE <-> RULE & K=K~ & !(r).(r:RULE => r|->r /: K);',
       'H : RULE <-> RULE & !(x).(x<:RULE & x/={} => #(r).(r:x & H[{r}]/\\x={}));',
       'D <: SafeStates & Pre:requirements-->POW(STATE) & Post:requirements-->POW(STATE);',
       'R0*R0/\\K={} & !(r,q).(r:R0 & q:R0 & r|->q:H => rank0(r)>rank0(q));',
       '!(s).(s:D => #(r).(r:R0 & r|->s:guard));',
       '!(d,s).(d:requirements & s:Pre(d)/\\SafeStates => #(r).(r:R0 & r|->s:guard & step(r|->s):Post(d) & !(q).(q:R0 & q/=r & q|->s:guard => rank0(r)>rank0(q))));',
       f'{st(safe_rules)} = {{r|r:RULE & !(s).(s:SafeStates & r|->s:guard => step(r|->s):SafeStates)}};',
       '!(s).(s:D => #(r).(r:R0 & r|->s:guard & !(q).(q:R0 & q/=r & q|->s:guard => rank0(r)>rank0(q))))',
       'END']
(ROOT/'GPCAContracts.mch').write_text('\n'.join(lines)+'\n')
with (ROOT/'states.csv').open('w',newline='') as f:
 w=csv.writer(f);w.writerow(['state','frame','output','pending','safe','required']);w.writerows((s,*v,int(s in safe),int(s in D)) for s,v in states.items())
report=dict(input_frames=len(frames),excluded_frames=[i+1 for i,x in enumerate(INPUTS) if x not in frames.values()],states=len(states),safe_states=len(safe),coverage_states=len(D),settled_safe_states=len(settled),environment_edges=len(E),safe_origin_environment_edges=sum(s in safe for s,t in E),rule_count=len(R),initial_certified=len(C0),semantically_safe_rules=sorted(safe_rules),unsafe_rules=sorted(R-safe_rules),rule_ids=rule_ids,certification_checks=sum(1 for r,s in G if s in safe),priority_changed_states=len(changed),priority_changed_frames=sorted(set(states[s][0] for s in changed)),cases=cases)
(ROOT/'results.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps(report,indent=2))
# B model for a finite candidate configuration catalogue. The validator checks
# each proposed configuration rather than assuming its expected acceptance.
case_ids=set(range(1,len(cases)+1))
cr={i:set(c['active']) for i,c in enumerate(cases,1)}
cp={i:c['rank'] for i,c in enumerate(cases,1)}
cc={i:set(c['certified']) for i,c in enumerate(cases,1)}
def nested(m,conv):return '{'+','.join(f'{k}|->{conv(v)}' for k,v in m.items())+'}'
def admission(cand,rank,C):
 return (f'{cand}<:{C} & {rank}:{cand}>->NATURAL & {cand}*{cand}/\\K={{}} & '
         f'!(r,q).(r:{cand} & q:{cand} & r|->q:H => {rank}(r)>{rank}(q)) & '
         f'!(s).(s:D => #(r).(r:{cand} & r|->s:guard)) & '
         f'!(d,s).(d:requirements & s:Pre(d)/\\SafeStates => #(r).(r:{cand} & r|->s:guard & step(r|->s):Post(d) & '
         f'!(q).(q:{cand} & q/=r & q|->s:guard => {rank}(r)>{rank}(q))))')
base=lines[:]
base[0]='MACHINE GPCADynamic'
base[1]+=',CANDIDATE_IDS,candRules,candRank,caseCertified'
base[9]+='' # keep declarations
idx=base.index('ASSERTIONS')
base[idx-1]+=' &'
base.insert(idx,f'CANDIDATE_IDS = {st(case_ids)} & candRules = {nested(cr,st)} & candRank = {nested(cp,fun)} & caseCertified = {nested(cc,st)}')
# Independent expected admission decisions for each original proposal.
base=base[:-1]
base[-1]+=';'
base.append(' &\n '.join(('('+admission(f'candRules({i})',f'candRank({i})',f'caseCertified({i})')+')' if c['outcome']=='accepted' else 'not('+admission(f'candRules({i})',f'candRank({i})',f'caseCertified({i})')+')') for i,c in enumerate(cases,1)))
base+=['VARIABLES state,certified,rules,priority',
       'INVARIANT state:SafeStates & certified<:RULE & !(r,s).(r:certified & s:SafeStates & r|->s:guard => step(r|->s):SafeStates) &',
       admission('rules','priority','certified')+' &',
       '!(s).(s:D => #(r).(r:rules & r|->s:guard & !(q).(q:rules & q/=r & q|->s:guard => priority(r)>priority(q))))',
       'INITIALISATION state::InitialStates || certified:=C0 || rules:=R0 || priority:=rank0',
       'OPERATIONS',
       'Environment(next) = PRE state|->next:env THEN state:=next END;',
       'React(r) = PRE r:rules & r|->state:guard & !(q).(q:rules & q/=r & q|->state:guard => priority(r)>priority(q)) THEN state:=step(r|->state) END;',
       'Certify(r) = PRE r:RULE-certified & !(s).(s:SafeStates & r|->s:guard => step(r|->s):SafeStates) THEN certified:=certified\\/{r} END;',
       'UpdateRules(i) = PRE i:CANDIDATE_IDS & '+admission('candRules(i)','candRank(i)','certified')+' THEN rules:=candRules(i) || priority:=candRank(i) END',
       'END']
(ROOT/'GPCADynamic.mch').write_text('\n'.join(base)+'\n')

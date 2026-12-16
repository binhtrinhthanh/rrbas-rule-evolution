MACHINE Witness
SETS STATE = {idle, pending, handled, bad}; RULE = {a,b,c,u}; REQ = {hazard}
CONSTANTS SafeStates, InitialStates, guard, step, env, C0, R0, rank0, K, H, D, requirements, Pre, Post
PROPERTIES
 SafeStates = {idle,pending,handled} &
 InitialStates = {idle} &
 guard = {a|->idle,a|->pending,b|->idle,b|->pending,c|->idle,c|->pending,u|->pending} &
 step = {(a|->idle)|->idle,(a|->pending)|->handled,(a|->handled)|->handled,(a|->bad)|->bad,
         (b|->idle)|->handled,(b|->pending)|->pending,(b|->handled)|->handled,(b|->bad)|->bad,
         (c|->idle)|->idle,(c|->pending)|->handled,(c|->handled)|->handled,(c|->bad)|->bad,
         (u|->idle)|->idle,(u|->pending)|->bad,(u|->handled)|->handled,(u|->bad)|->bad} &
 env = {idle|->pending,handled|->pending} &
 C0 = {a,b} & R0 = {a,b} & rank0 = {a|->2,b|->1} &
 K = {a|->c,c|->a} & H = {b|->c} &
 D = {idle,pending} & requirements = {hazard} &
 Pre = {hazard|->{pending}} & Post = {hazard|->{handled}}
ASSERTIONS
 SafeStates <: STATE;
 InitialStates <: SafeStates & InitialStates /= {};
 guard : RULE <-> STATE;
 step : (RULE*STATE) --> STATE;
 env : STATE <-> STATE & env[SafeStates] <: SafeStates;
 C0 <: RULE & !(r,s).(r:C0 & s:SafeStates & r|->s:guard => step(r|->s):SafeStates);
 R0 <: C0 & rank0 : R0 >-> NATURAL;
 K : RULE <-> RULE & K = K~ & !(r).(r:RULE => r|->r /: K);
 H : RULE <-> RULE & !(x).(x<:RULE & x/={} => #(r).(r:x & H[{r}]/\x = {}));
 D <: SafeStates & requirements <: REQ;
 Pre : requirements --> POW(STATE) & Post : requirements --> POW(STATE);
 R0*R0 /\ K = {};
 !(r,q).(r:R0 & q:R0 & r|->q:H => rank0(r)>rank0(q));
 !(s).(s:D => #(r).(r:R0 & r|->s:guard));
 !(d,s).(d:requirements & s:Pre(d)/\SafeStates => #(r).(r:R0 & r|->s:guard & step(r|->s):Post(d) & !(q).(q:R0 & q/=r & q|->s:guard => rank0(r)>rank0(q))))
VARIABLES state, certified, rules, priority
INVARIANT
 state : SafeStates &
 certified <: RULE &
 !(r,s).(r:certified & s:SafeStates & r|->s:guard => step(r|->s):SafeStates) &
 rules <: certified & priority : rules >-> (1..3) &
 rules*rules /\ K = {} &
 !(r,q).(r:rules & q:rules & r|->q:H => priority(r)>priority(q)) &
 !(s).(s:D => #(r).(r:rules & r|->s:guard)) &
 !(d,s).(d:requirements & s:Pre(d)/\SafeStates => #(r).(r:rules & r|->s:guard & step(r|->s):Post(d) & !(q).(q:rules & q/=r & q|->s:guard => priority(r)>priority(q)))) &
 !(s).(s:D \/ (union(ran(Pre))/\SafeStates) => #(r).(r:rules & r|->s:guard & !(q).(q:rules & q/=r & q|->s:guard => priority(r)>priority(q))))
INITIALISATION state :: InitialStates || certified:=C0 || rules:=R0 || priority:=rank0
OPERATIONS
 React(r) = PRE r:rules & r|->state:guard & !(q).(q:rules & q/=r & q|->state:guard => priority(r)>priority(q)) THEN state:=step(r|->state) END;
 Environment(next) = PRE state|->next:env THEN state:=next END;
 Certify(newRules) = PRE newRules<:RULE-certified & newRules/={} & !(r,s).(r:newRules & s:SafeStates & r|->s:guard => step(r|->s):SafeStates) THEN certified:=certified\/newRules END;
 UpdateRules(cand,ranking) = PRE cand<:certified & ranking:cand>->(1..3) & cand*cand/\K={} &
 !(r,q).(r:cand & q:cand & r|->q:H => ranking(r)>ranking(q)) &
 !(s).(s:D => #(r).(r:cand & r|->s:guard)) &
 !(d,s).(d:requirements & s:Pre(d)/\SafeStates => #(r).(r:cand & r|->s:guard & step(r|->s):Post(d) & !(q).(q:cand & q/=r & q|->s:guard => ranking(r)>ranking(q))))
 THEN rules:=cand || priority:=ranking END
END

# External SMT validation, dynamic certification and negative controls

This research artifact extends the earlier RRBAS GPCA and finite admission experiments. It is a research abstraction, not device software.

## Reproduce
Python 3.12 standard library; native Z3 shared library (tested Z3 4.13.3.0, libz3.so.4 on Linux). No Python z3 package required. Run, sequentially, optionally pinned to one available CPU:
```sh
python z3_validation.py > external.log
python negative_controls.py > negative.log
python analyze_certification.py
```
The reported experiment pinned Python to CPU 2 using taskset, AMD EPYC 9V74. The base SMT-LIB files are exported by z3_validation.py. The CSV records each candidate, operation, seed, previous certificate-set size, decision, and both timing measurements (ns). Reconstruct C from the initial set and accepted certify events and replay the candidates. Timed Z3 calls include query string construction, native API, push/assert/check-sat/pop, but exclude initial context construction and fixed semantic predicate encoding. Membership/empty batch checks short-circuit before the solver call; certification-analysis.json separates eligible requests. Proposed timings include direct semantic certification or incremental admission; do not compare this solver encoding as a universal Z3 performance claim.

## Encoding
A fixed existential state s ranges over the finite concrete domain. For every rule the enabled, unsafe-transition and failed-response predicates are independently derived from source guard/action semantics (GPCA) or range definitions (synthetic), not from Python admission bitsets. Candidate rank -1 denotes inactive; nonnegative rank denotes active. The query fixes each rank and certificate membership then asks whether a violating state exists: duplicate priorities, incompatibility, precedence, uncertified/unsafe active rule, uncovered required state, or a maximal enabled rule whose action fails response. SAT is rejection, UNSAT is acceptance. For certificate-extension batches, the query seeks a safety counterexample for a newly proposed rule; invalid empty/overlapping batches are rejected by the event precondition in both implementations. No unknown or timeout was returned. The fixed encoding contains no assumption that candidate updates satisfy these predicates.

Each seed starts with C0 (not all safe rules) and an admissible B0, then interleaves Certify and UpdateRules. Only accepted actions change C or B. A failed certification leaves C unchanged. UpdateRules cannot activate an uncertified rule. Z3 is an independent solver, although the semantic specification is intentionally shared. The solver session is reused across queries rather than constructed afresh each time.

## Negative controls
32 groups x 7 isolated condition omissions = 224 constructed cases. Each update intentionally violates exactly one of certificate membership, priority injectivity, incompatibility, precedence, coverage, or response over covered states. The omitted-condition predicate variant accepts it; original incremental admission and Z3 reject it. A seventh case omits local semantic safety in Certify, which accepts a deliberately unsafe rule. These are controlled predicate-level negative controls, not 224 independent real defects, nor mutated Event-B PO runs.

## Limitations
Only the finite GPCA abstraction and two synthetic sizes use the SMT solver. It is not a solver scalability experiment up to 6,145 rules. The separate earlier scalability artifact handles that workload against an optimized full bitset baseline. Dynamic certification operates within a fixed candidate universe. It is not synthesis of unseen rules or live device validation. Z3 cannot independently validate whether the underlying requirements correctly model a real device.

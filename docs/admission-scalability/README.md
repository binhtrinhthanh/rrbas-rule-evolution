# Admission cost and scalability experiment

This experiment extends the earlier RRBAS Event-B and GPCA artifacts. It tests an executable incremental admission implementation, not incremental Rodin proof generation. Python 3.12; standard library only. The GPCA fixture is a research abstraction, not a clinical device implementation.

## Reproduction
Run sequentially (optionally pin both commands to the same available CPU):
```sh
python benchmark.py > run.log
python gpca_semantic_baseline.py > gpca-direct.log
python analyze.py
```
The reported measurements used taskset -c 2, with both timed runs executed sequentially. Timing is in nanoseconds in the CSV, microseconds in summaries. Hardware: AMD EPYC 9V74; Linux. No process-level timing/memory instrumentation is claimed. Values will depend on the host. Seeded proposals and decisions should reproduce.

## Algorithms
- Full-direct (GPCA only): independently evaluates original guard/action/state predicates for certification of every active rule, structural admissibility, coverage and priority-selected response. No bitset cache. Implemented in gpca_semantic_baseline.py.
- Full-cert-scan: full bitset recheck of all active certificates (precomputed violation masks), all structural constraints and all required states.
- Full-cached: same precomputed certificate set and bitset operations as incremental; full structural and required-state scan on every proposal. This is the primary optimized reference.
- Incremental: derives changed rule IDs (including changes to rank), checks only changed certifications and incident structural edges, constructs union of changed guards, and checks coverage/response only on that union intersected with the required domain. It scans active rules to find relevant ones, so it is not constant-time in the rule count.
- Independent state-wise selection oracle crosschecks 1,902 proposals, including all 1,800 GPCA proposals in the principal run. The separate raw guard/action checker crosschecks another 1,800 GPCA proposals in a separate paired workload.
 
The current configuration is known admissible. For an unchanged state outside the union of changed guards, its enabled active rules and their ranks are unchanged, hence so is its selected rule and successor. Any new structural violation must involve a changed rule; global rank uniqueness is rechecked every time. Certificate membership of unchanged rules is preserved. These facts establish equivalence to the full check for fixed domain/model data and a valid previous configuration. For these fixtures all response preconditions coincide with coverage domain D; the general implementation must use D union all safe response preconditions and check each applicable postcondition. All eligible safe rules are pre-certified; no online certification event, rule-universe extension, memory cost, Rodin reproof time, or live process I/O is benchmarked. Direct GPCA certification setup is timed separately. Proposal construction and commitment are excluded, change-set derivation is included. Methods short-circuit on failure; method order randomized per proposal.

## Workloads
GPCA: 12 seeds x 150 updates. Synthetic: 6 candidates per group, two initially active; one global response-failing but locally safe candidate; independent partitions plus overlapping local rules, explicit incompatibility and mandatory precedence constraints. Random edits include add, delete, replace, rank changes, and duplicate-rank invalid proposals. Valid bulk workloads raise selected ranks in the initial two-safe-rules-per-group configuration. Global overlap workloads add a low-priority global rule, remove it, or propose it at highest priority (rejected). Separate fixed-rule-count state scaling holds 769 candidates constant. All synthetic data are generated, not field traces. Sequences commit only accepted proposals and reset per seed.

## Results and limitations
raw.csv, summary.json, seed-analysis.json, gpca-direct-raw.csv and gpca-direct-summary.json are primary results. P95 is the lower empirical 95th percentile. Seed analysis bootstraps medians of seed-level ratios; descriptive only. 17 no-op proposals are retained, identifiable by changed=0. The direct GPCA run uses a distinct randomized method-order sequence, so compare only within that paired run. Large invalid bulk workloads may reject early in the full scan, making incremental slower. Global edits can remove locality. No claim of universal improvement or industrial scalability, or superiority over an external named verifier.

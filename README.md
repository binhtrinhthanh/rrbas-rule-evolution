# Correctness preservation under rule evolution

Research artifact for an Event-B framework for correctness-preserving rule
evolution in reactive rule-based autonomous systems.

| Directory | Contents |
| --- | --- |
| [code](code/) | Benchmark runners, validators, analysis scripts and Rodin batch harness |
| [models](models/) | Native Rodin projects and proof artifacts, Classical B models and SMT-LIB encodings |
| [data](data/) | GPCA inputs, archived RuleLogic traces and ClassBench-ng rules with source licenses |
| [results](results/) | Original JSON summaries, raw CSVs, proof inventories and logs |
| [docs](docs/) | Workload definitions, provenance and reproduction instructions |

## Requirements

Use Python 3.12. Install the Python dependencies with
\`python -m pip install -r requirements.txt\`. SMT experiments use the native
Z3 4.13.3 shared library (\`libz3.so.4\` on Linux). The formal runs use ProB CLI
1.16.1 and Rodin 3.8.0 with the plug-in versions in the [Rodin guide](docs/rodin.md).
Install these native tools separately.

## Reproduce

Stage each workload into a fresh output directory. Staging copies the
original fixtures and results so the scripts can use their native relative paths
and replace working copies without modifying the reference results.

\`\`\`sh
python code/stage.py smt-validation runs/smt-validation
cd runs/smt-validation
python negative_controls.py
\`\`\`

From the repository root, use \`python code/stage.py SUITE runs/SUITE\` for
each suite and run the commands below from the resulting directory.

| Suite | Commands or instructions |
| --- | --- |
| \`gpca\` | \`python generate_and_check.py\`, \`python cache_model.py\`, \`python explore.py\`. For ProB run \`probcli GPCADynamicCached.mch -assertions -p TIME_OUT 30000 -strict\` and \`probcli GPCADynamicCached.mch -model_check -p MAX_OPERATIONS 200 -p MAX_INITIALISATIONS 10 -p TIME_OUT 30000 -strict\`. |
| \`consistency\` | \`probcli Witness.mch -assertions -strict\` and \`probcli Witness.mch -model_check -p MAX_OPERATIONS 500 -p MAX_INITIALISATIONS 10 -strict\`. |
| \`admission-scalability\` | [Baseline and scaling commands](docs/admission-scalability/README.md) |
| \`smt-validation\` | [SMT, dynamic certification and omission controls](docs/smt-validation/README.md) |
| \`rulelogic\` | [IBM RuleLogic replay](docs/rulelogic/README.md) |
| \`classbench\` | [ClassBench-ng replay and exact SMT checks](docs/classbench/README.md) |

## Evidence map

| Result | Files |
| --- | --- |
| Generic proofs and GPCA certificate theorems | [Rodin projects](models/rodin/) and [proof inventories](results/rodin/) |
| Concrete GPCA verification and ablation | [Exploration and ablation summary](results/gpca/exploration-results.json) and [ProB log](results/gpca/prob-cached-modelcheck.log) |
| Independent decisions and controls | [Z3 comparison](results/smt-validation/external-summary.json) and [negative controls](results/smt-validation/negative-summary.json) |
| RuleLogic | [Principal abstraction replay](results/rulelogic/abstract-summary.json) |
| ClassBench-ng | [Finite replay](results/classbench/summary.json) and [large-instance exact replay](results/classbench/large-exact-summary.json) |
| Admission efficiency | [Scaling summary](results/admission-scalability/summary.json) and [direct GPCA baseline](results/admission-scalability/gpca-direct-summary.json) |

Run \`sha256sum -c SHA256SUMS\` at the repository root to verify the snapshot.
Third-party data retain the source [RuleLogic license](data/rulelogic/source/LICENSE)
and [ClassBench archive license](data/classbench/SOURCE-LICENSE).

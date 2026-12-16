# RRBAS rule evolution: verification continuation

Research artifacts (finite GPCA abstraction, **not** clinical device software).

## Results
- Generic Event-B: 43/43 POs discharged; 41 automatic (PP), two repeatable scripted interactive proofs (max_rule/THM and availability/THM). Independent source-only replay reproduced the result.
- GPCA finite full-state certificates: 98/98 automatic (PP); independent source-only replay reproduced the result. The 98 obligations are exact frame-partitioned decompositions of 16 concrete properties, including a negative certificate witness. They are literal finite-set certificates computed from the concrete definitions, not universal symbolic proofs or a proof of an industrial implementation.
- The earlier ProB finite instantiation, Python exploration and randomized admission evaluation are included separately. The finite transition exploration uses a bounded configuration catalogue, not every possible update.
- No TCAS experiment is claimed in this continuation.

## Reproduce Rodin
Use Rodin 3.8.0 Linux with OpenJDK 21, ECJ, Atelier B core 1.7.1.r16756/Linux 2.4.0.r16756 and SMT CVC4 (SMT plug-in 1.5.0.c5fa8c25, core 1.4.0.c5fa8c25). Install the plug-ins in Rodin and register them in its bundles.info. Place the original Rodin archive (SHA-256 checked by build.sh), extracted rodin directory and ecj.jar in code/rodin/. The third-party binaries are not bundled. The batch harness is included in source.
 
Copy .project and only .buc/.bum files to a new generic replay directory. Copy .project and .buc to a separate certificate replay directory. Use absolute paths for these projects and separate workspace directories. From code/rodin/ run:
 
    JAVA_TOOL_OPTIONS='-Drrb.scriptMax=true -Drrb.autoTactic=com.clearsy.atelierb.provers.core.pp' RRB_WS=/tmp/rrb-generic-workspace ./build.sh /absolute/path/to/generic-replay RRBAS-Dynamic
    JAVA_TOOL_OPTIONS='-Drrb.scriptMachine=true -Drrb.autoTactic=com.clearsy.atelierb.provers.core.pp' RRB_WS=/tmp/rrb-generic-workspace ./build.sh /absolute/path/to/generic-replay RRBAS-Dynamic
    JAVA_TOOL_OPTIONS='-Drrb.autoTactic=com.clearsy.atelierb.provers.core.pp' RRB_WS=/tmp/rrb-certificate-workspace ./build.sh /absolute/path/to/certificate-replay GPCA-PartitionedCertificates
    python count.py /absolute/path/to/generic-replay
    python count.py /absolute/path/to/certificate-replay

The two generic passes are intentional. The second scripts the availability theorem after the context lemma is available. Proof status is read from .bps, not inferred from log text; scripted proofs are identified as interactive. The original and clean-replay source files were byte-identical.

## Finite certificates
Run python generate_partitioned_certificates.py from a staged gpca directory (it regenerates derived files). The partition-evidence.json records exact cell membership. The supplied ProB logs record separate semantic assertions and bounded state exploration. The supplied exploration-results.json records prior randomized candidate tests; those are not independent proof obligations.


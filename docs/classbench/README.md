# Cross-domain benchmark: ClassBench-ng IPv4 packet classification

Source archive: https://github.com/JiaChangGit/classbench-packet-classification, commit 58ddc8037f01bdf8c64d395ca3ba94260153ad03, classbench-ng/acl1_20000.txt. The archived file contains 2,572 nonempty records, not 20,000. The upstream generator is https://github.com/classbench-ng/classbench-ng. The source archive is redistributed with its GPLv3 license (SOURCE-LICENSE). No real deployed network policy is represented.

## Reproduce
Python 3.12, NumPy 2.3.5, native Z3 4.13.3 via libz3.so.4.
```sh
python run.py > run.log
python exact_large.py > large-exact.log
```
Reported timings use taskset -c 2 on AMD EPYC 9V74. Source-order prefixes of 64, 128, 256, 1024, 2572 are used. Exact source file SHA-256 is in summary.json. Packet generator is deterministic and generates witnesses of every source guard and random/background headers; packets are generated, not captured traffic. All six fields are respected: src/dst IPv4, src/dst port, protocol, extra flags. Header space is 120 bits.

## Admission contract
The benchmark provides guards but not a domain-specific output safety policy. The research instantiation attaches abstract labels: default (0), TCP class (1), UDP class (2). Exact protocol-matching source rules are assigned the respective class; otherwise they have default. Local rule certification allows TCP/UDP labels only on the corresponding protocol. All inputs must get an output and a designated TCP port-range subset must receive class 1. This is a synthetic classification contract, not an operational firewall policy or safety specification supplied by ClassBench-ng. The initial configuration follows source first-match order, includes a universal default and a higher-priority required-region rule. Alternative source-guard rules use default labels, plus one unsafe universal TCP-label candidate. There are 2n+3 candidates; source guards are unchanged. K and H are empty for this instance; the evaluation targets priority, coverage and response. No real packet is transmitted.

## Verification
The principal run compares cached full and incremental admission over the same finite replay domain, 3,600 proposals, all decisions agree; at 64/128/256 source rules the same 1,200 proposals additionally receive exact full and restricted SMT queries over the entire 120-bit header domain. Only exact-accepted proposals commit in these three runs. At 1024 and 2572, the 2,400 principal proposals commit based on finite replay results; they are NOT all claimed to have been checked over the full header space. Local certificate membership is exact for all rule counts because a nondefault label requires the corresponding exact protocol mask; the small workloads additionally use SMT to establish the certificate.

The separate exact_large.py run starts independently and evaluates 120 proposals per large instance via full and localized SMT and finite replay; only proposals accepted by both exact queries commit. Thus 1,440 total sampled proposals are independently crosschecked against exact SMT, and 8 additional directed controls (remove default, remove required response, unsafe label, remove one source rule) pass expected admission decisions. The source-based certificate is shared by the large exact queries, not reconstructed by Z3 for each rule. No timeouts/unknown in these runs. The localized SMT encoding still constructs full ordered expressions and is not faster than the full solver in these tests. Bitset replay results are finite evidence and cannot replace exact proof.

Timing includes checking candidate, construction of change sets and query strings, solver API. Excludes data preparation and commit. The full and incremental methods are run in fixed order in this artifact, unlike the previous synthetic benchmark; timings are descriptive. No new Rodin proof obligations or deployed controller are claimed. The exact SMT models and raw per-proposal timings are included.

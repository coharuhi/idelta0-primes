# The six-layer expansion

The upstream reference is [coharuhi/idelta0-primes](https://github.com/coharuhi/idelta0-primes/tree/c0e96ef7f9ec05739d5f2c273185de1a427ec34d). Use the two large archives to replay the literal derivations without building the writers. The small archive contains the source, the changes relative to the reference, the mathematical draft source, and the separate small digital proofs. All the replays here start from the original **relational** WPHP goal.

## Counting the remaining instructions

In a summation instruction the weight is a bounded formula. Mark its whole syntactic ancestry if any wide graph occurs there. The maximum depth of a short graph or a summation law is one plus the maximum depth in its weight. The marked ancestry is propagated through the syntax DAG. Run `python3 -m leanless.layers` from the LK directory with the original expanded-rule stream `certs/wphp.lk` to check the following totals. A graph is a syntax declaration. A law is a proof instruction.

| Depth | Pure short laws | Their graphs | Other short laws | Their graphs | Wide laws |
|---:|---:|---:|---:|---:|---:|
| 1 | 170 | 8,551 | 0 | 0 | 0 |
| 2 | 68 | 3,113 | 0 | 0 | 0 |
| 3 | 184 | 6,902 | 0 | 0 | 0 |
| 4 | 268 | 8,130 | 0 | 0 | 16 |
| 5 | 180 | 5,168 | 129 | 15,645 | 0 |
| 6 | 48 | 1,310 | 274 | 17,567 | 0 |
| 7 | 0 | 0 | 188 | 6,178 | 0 |
| 8 | 0 | 0 | 226 | 7,580 | 8 |
| 9 | 0 | 0 | 316 | 12,155 | 8 |
| 10 | 0 | 0 | 660 | 33,198 | 0 |
| 11 | 0 | 0 | 268 | 9,875 | 0 |
| 12 | 0 | 0 | 108 | 3,996 | 0 |

There are 918 purely short calls and 33,174 corresponding graphs. The original proof has 3,087 short and 32 wide calls. After these six layers the obstacle is concentrated in 32 wide calls and 2,169 short calls that use wide expressions directly or indirectly. A replacement for a wide graph may change all the later weights that mention it.

## What was checked

The extended three-layer run concluded the unrestricted formula in 254,049,569 inferences, retaining 2,665 short and 32 wide calls. A separate primitive conjunction of the first 422 laws took 228,556,307 inferences, including 130 bounded inductions. The six-layer **primitive** conjunction took 454,420,765 inferences, including 268 bounded inductions, 125,549,952 declarations and 385 keep lists. The standalone large replay archives contain the counters and instructions for both six-layer targets. In particular `joint6` has a different goal from `wphp6`.

The earlier prototype of 65,464,954 inferences concerned an arbitrary short weight. The writer now generalizes simultaneously over families of weights. A selector tag chooses a template. A vector of parameters supplies the actual terms. For deeper levels the writer factors out common term constructors across columns of the family. It stops splitting when the constructors disagree. Every concrete instance is reconstructed. The primitive output instantiates the general lemma and proves the necessary transports by equality.

Layer 3 has 50 tags with at most 214 slots. Layers 4, 5 and 6 have 86, 72 and 24 tags, with maxima 125, 129 and 120 slots. A simultaneous equality proof transports a conjunction of parameter equations through one traversal of the expression. Earlier identity sequents are retained at explicit keep instructions. The CPython writer extension, catalogues, grouping and equality policy are solely generation aids. Neither verifier imports them. See `parallel.py`, `enclose.py`, `factor_terms.py` and `regular.py`.

## Regeneration notes

These commands are for experiments with the writers. The two large archives already have the proof data. Rebuilding the full source proof and expanding it takes substantial storage and CPU time. The commands below refer to the unchanged upstream input and the preceding two-level data. Start with the two-level generator in [Reproduce.md](Reproduce.md), through `bash leanless/combine.sh`. Retain its generated directories. Use a fresh checkout for this purpose. The old replay and bundle names in that historical note refer to the earlier files.

```sh
set -eo pipefail
ulimit -s 262144
python3 -m leanless.scan 3
python3 -m leanless.third classify
bash leanless/compilewriter.sh
g++ -std=c++17 -O3 leanless/nextindex.cpp -o certs/third/index
certs/third/index $(cat certs/large/adapter.txt) 4804638 <certs/deeper/nested.lk >certs/third/core.txt
bash leanless/write3.sh
bash leanless/combine3.sh

python3 -m leanless.shortscan certs/regular 4 6
python3 -m leanless.factor_terms certs/regular 4 6
g++ -std=c++17 -O3 leanless/locate.cpp -o certs/regular/locate
xz -dc certs/short3/third.lk.dxz | certs/short3/delta decode | certs/regular/locate $(cat certs/deeper/adapter.txt) 3 19140 >certs/regular/resume3.txt
bash leanless/write_layers.sh 4 6
bash leanless/join_layers.sh 6

python3 -m leanless.blocks_check certs/regular
g++ -std=c++17 -O3 certs/regular/strict.cpp -o certs/regular/strict
g++ -std=c++17 -O3 certs/regular/prime_verify.cpp -o certs/regular/verify
bash leanless/check_layers.sh 6 joint
bash leanless/check_layers.sh 6 wphp
```

The two hardcoded numbers above are proof references for this specific build. If the preceding writers change, these and the numbers in shell scripts can require updating. Build the Python extension with headers matching the interpreter. Rebuild catalogues locally. They use Python pickle and are outside the checking path. The smaller C++ verifier uses compact immutable sets for variable supports. Its hash buckets are followed by exact vector comparisons. The source of that version is generated by `blocks_check.py` from the ordinary checkers. Earlier versions using denser representations ran out of memory here.

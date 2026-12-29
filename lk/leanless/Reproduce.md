# Reproduction and verification

## Standalone checking

There are two independent downloads. Both are plain zip archives. Extract each in a separate directory. Bash, xz, g++ with C++17 and Python 3 suffice on Linux. Use a 64-bit machine. Run one large replay at a time.

The large replay archive has its own instructions. Run `bash prepare.sh` then `bash replay.sh joint` there. The optional `bash replay.sh wphp` checks the extended result. It still accepts both summation schemata.

The research archive has `research.patch`, an `lk/` directory and the actual prototype data. The primitive proofs are already emitted. For a first check from the research archive root, use

```sh
sha256sum -c SHA256SUMS
cd lk
python3 -m leanless.audit wphp_range product
python3 -m leanless.audit interval
```

The target reconstructor and checker are independent of the writers. The Python audit uses a bounded cache for capture-checking substitutions. The two commands can take several minutes. For the prototype from the same directory, use

```sh
set -eo pipefail
g++ -std=c++17 -O3 leanless/delta.cpp -o delta
g++ -std=c++17 -O3 leanless/strict.cpp -o strict
xz -dc prototype/fastsum.goal.xz > fastsum.goal
xz -dc prototype/fastsum.lk.dxz | ./delta decode | ./strict fastsum.goal /dev/stdin
```

To use Python for the last step, substitute `python3 check.py fastsum.goal /dev/stdin` for `./strict fastsum.goal /dev/stdin`. The prototype has 65,464,954 inferences. It proves a single general prefix theorem.

## Regenerating the small proofs

The source patch is relative to [this upstream revision](https://github.com/coharuhi/idelta0-primes/tree/c0e96ef7f9ec05739d5f2c273185de1a427ec34d). Apply it in a fresh checkout. The research archive deliberately omits the rest of the upstream repository. The following commands start in its parent directory and treat the location of the extracted archive as a shell variable.

```sh
export RESEARCH=/absolute/path/to/extracted/research/archive
git clone https://github.com/coharuhi/idelta0-primes.git
cd idelta0-primes
git checkout --detach c0e96ef7f9ec05739d5f2c273185de1a427ec34d
git apply --check "$RESEARCH/research.patch"
git apply "$RESEARCH/research.patch"
cd lk
python3 -m leanless.rebuild
```

The upstream `rules` stage generates the small seed, growth and clipping files. The interval writer uses their individual primitive inferences. No rule-registration artifact is used by the final checker. The `primes.py` change supplies an optional local collision argument for the small arithmetic consequences. Its default behavior is preserved. No change was made to the upstream primitive checker.

To regenerate the standalone prototype after this build, run

```sh
python3 -m leanless.fastsum 17
python3 check.py certs/narrow/fastsum.goal certs/narrow/fastsum.lk
```

## Regenerating the two-level integration

Start in `lk/` of the patched repository. Reserve plenty of disk space for plain-text streams, intermediate catalogues and the upstream build. Avoid stale catalogues. The catalogue files are local Python pickles and should only be loaded if made by your own preceding scan.

```sh
set -eo pipefail
python3 prove.py wphp --emit --jobs 4
mkdir -p certs/large certs/deeper certs/narrow
d=certs/large
e=certs/deeper
g++ -std=c++17 -O3 leanless/index.cpp -o "$d/index"
g++ -std=c++17 -O3 leanless/attach.cpp -o "$d/attach"
g++ -std=c++17 -O3 leanless/joint.cpp -o "$e/joint"
g++ -std=c++17 -O3 leanless/strict.cpp -o "$e/strict"
python3 -c "from pathlib import Path; import verify; verify.build_checker(Path('certs/large').resolve())"
python3 -m leanless.scan
python3 -m leanless.catalog
python3 -m leanless.leaf 17 51
python3 check.py "$d/leaves.goal" "$d/leaves.lk"
python3 -m leanless.adapter eqs
python3 -m leanless.adapter
python3 -m leanless.scan 2
python3 -m leanless.catalog 2
python3 -m leanless.nested eqs
python3 -m leanless.nested 17 23 | tee "$e/steps.txt"
bash leanless/combine.sh "$e/steps.txt"
bash leanless/stream.sh joint | "$e/strict" "$e/joint.goal" /dev/stdin
bash leanless/stream.sh wphp | "$d/verify" "$d/S.rule" "$d/G.rule" certs/wphp.goal /dev/stdin --wphp
```

Use `bash leanless/merge.sh` after the adapter if the intermediate one-level result is also wanted. This writes an additional multi-gigabyte file. The 51 and 23 are the template counts for this particular input. The offsets and retained proof references depend on it. The two-level generator should be revisited before changing the upstream proof. In particular it currently assumes depth 17 for the lower graph.

The original full run used `python3 prove.py --emit --jobs 4`, which also prepares the arithmetic consequences. Its 609 modules finished in about 67 minutes. The first selector took about 9 minutes to generate, the second about 15 minutes. A fresh replay of precomputed proof data is much cheaper.

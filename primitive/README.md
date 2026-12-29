# Verify WPHP(R) in primitive LK

[Workflow](../.github/workflows/primitive.yml) · [Runs](https://github.com/coharuhi/idelta0-primes/actions/workflows/primitive.yml) · [Verification guide](guide.pdf) · [Symbol counts](size/README.md) · [One-shear estimates](SIZE.md)

For every positive $n$, if each input below $n+n$ is related to an output below $n$, some output has two distinct inputs. The binary predicate $R$ is free and can occur in bounded induction. There is no functionality hypothesis. Inspect the [28-declaration goal](../lk/certs/wphp.goal) or the [short independent description](../lk/leanless/orbit/claim.py).

| Edition | Inferences | Bounded inductions | One measured plain replay | Peak verifier memory |
| --- | ---: | ---: | ---: | ---: |
| [Strict multiset LK](strict/Calculus.md) | 115,472,649 | 2,948 | 8m 15s | 2,292 MiB |
| [Set LK](set/Calculus.md) | 42,463,810 | 2,948 | 6m 41s | 2,210 MiB |

The [first GitHub Actions run](https://github.com/coharuhi/idelta0-primes/actions/runs/52489709940) finished in **2m 15s** with the two jobs running in parallel. The [strict step](https://github.com/coharuhi/idelta0-primes/actions/runs/52489709940/job/162384496647) took 2m 05s and the [set step](https://github.com/coharuhi/idelta0-primes/actions/runs/52489709940/job/162384497084) took 1m 41s. These step times include compilation and controls. The table above gives separate local measurements. Timings depend on the machine.

Strict LK starts identity at atoms and records weakening and contraction. The second version uses set contexts and general identity. Both allow cuts, reuse of proved sequents and shared expression syntax. Neither has a built-in counting rule. The input text contains 4,801,654,337 bytes and 2,771,733,899 bytes respectively. Each job streams its own complete proof to a single verifier process.

## Quick reproduction

From the repository root on 64-bit Linux, use Bash, Git, Python 3, xz, sha256sum and a C++17 compiler. Allow about 4 GiB available memory for one check. The following retrieves the same [proof data](https://github.com/coharuhi/idelta0-primes/tree/61ab6cd3d134a3b0d38594c6ab55f4cc23259be7/certificates) as CI in a separate directory. A shallow checkout keeps the history small.

```bash
git init ../wphp-data
git -C ../wphp-data fetch --depth=1 https://github.com/coharuhi/idelta0-primes.git 61ab6cd3d134a3b0d38594c6ab55f4cc23259be7
git -C ../wphp-data checkout --detach FETCH_HEAD
bash primitive/check.sh ../wphp-data/certificates strict
bash primitive/check.sh ../wphp-data/certificates set
```

The two replay commands are independent. Require exit status zero and the final OK record with the expected inference and induction counts. The workflow runs each in its own 60-minute job on proof-related pushes and pull requests. It can also be started manually. The data branch is `wphp-certificates`. Only compressed data is read from the pinned commit. The goal, code and SHA-256 manifests come from the source checkout. CI does not restore a saved verifier result.

## Reading the counts

The inference counts use shared syntax and allow references to previous proof lines. The [expanded sizes](size/README.md) are enormous. The largest set-LK formula costs about $2.17\times10^{241}$ primitive symbols with all syntax written out. See also the [512-level counter](size/COUNTER.md) for a separate attempt to reduce depth and formula size in the one-shear approach.

## What to audit

Read [check.sh](check.sh), [linecheck.cpp](../lk/leanless/orbit/linecheck.cpp) and [setcheck.cpp](set/setcheck.cpp). The plain checkers ignore memory hints. The [storage filter](../lk/leanless/orbit/shrink.cpp) decodes numeric fields. The checkers validate every proof line, including intermediate lines that are later dropped. The last selected sequent must consist solely of the external goal. The scripts also test rejection of malformed inferences. These executable checks depend on their implementation and runtime.

The [older LK workflow](../.github/workflows/lk.yml) regenerates the macro and factored versions and covers the arithmetic conclusions too. The new workflow checks the literal full derivation of **doubling**. Its proof follows the earlier argument. The [one-shear draft](../idelta0-primes-proof.pdf) uses a different construction. Its eleven auxiliary proofs can be checked separately with the same data checkout.

```bash
bash primitive/auxiliary.sh ../wphp-data/certificates
```

See [short counts](counters/README.md) and [decoder lemmas](decoder/README.md) for precise statements, including the hypotheses of the conditional results. The [six-page guide](guide.pdf) also describes alternative checkers from the original standalone archives. The commands above are for this Git checkout.

## Rebuilding the proof

Replay needs no generator. To work on the generator, first unpack its additional inputs in a **fresh** source checkout. The archive contains only input proofs and goals under lk/certs and lk/seeds. Run from the repository root.

```bash
manifest="$PWD/primitive/extras.sha256"
(cd ../wphp-data/certificates/extras && sha256sum --strict -c "$manifest")
tar --keep-old-files -xJf ../wphp-data/certificates/extras/inputs.tar.xz
cd lk
bash leanless/orbit/regenerate.sh "$PWD/experiment" columns
```

See the [generator notes](../lk/leanless/orbit/README.md) for dependencies, the set conversion and alternative replays. A rebuild takes considerably more disk and time than replay. The full derivation was built in stages. The regeneration script has been tested in sections. The two distributed proofs have been replayed end to end.

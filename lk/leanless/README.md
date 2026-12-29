# Relativized WPHP in bounded arithmetic

**29 December 2026.** The [primitive proof and replay instructions](../../primitive/README.md) now cover the full doubling theorem with a free relation. The multiset derivation has 115,472,649 LK inferences, including 2,948 bounded inductions. Every weakening and contraction is explicit. No counting instructions remain. A second presentation uses set sequents and general identity, with 42,463,810 inferences and the same arithmetic rules. These results concern WPHP(R) itself.

## Earlier builds

Research snapshot, 28 December 2026. At this stage the unrestricted primitive derivation was incomplete. Its target was
$$
 \forall n>0\,\big[(\forall x<2n\ \exists y<n\ R(x,y))
 \to \exists x,z<2n\ \exists y<n\,
 (x\ne z\land R(x,y)\land R(z,y))\big].
$$
The original relation has no functionality hypothesis. It may occur in bounded induction. The desired digital endpoint is a primitive proof with exactly the separate target `certs/wphp.goal`. All commands on this page start in the archive's **lk** directory.

## Start with the short replays

Use a 64-bit machine with Python 3.11 or later. These steps require only the standard library. Run one of the larger audits at a time.

```sh
python3 -m leanless.audit padding dyadic_update missed_word quadratics
python3 -m leanless.audit cyclic widths positions
python3 -m leanless.audit conditioning quarters folds reveals
python3 -m leanless.audit wphp_range wphp_size
python3 -m leanless.audit anchor_separate
```

The independent constructor in `audit.py` imports the primitive Python checker, reads the supplied goal, reconstructs the intended formula and checks exact syntax identity. It replays the proof with a bounded substitution cache. The test for `wphp_range` includes the explicit guard $n\le 2^{2^{128}}$. The proof for `wphp_size` uses an explicit logarithmic size witness. In the largest targets the two log axioms and totality are included as proved statements, and the bounded oracle-free log definition is extracted from the goal. The audit checks its required characterizing laws. It does not certify that the interpretations suggested for auxiliary tables work.

For a faster check against a supplied goal on Linux use the following. Inspect `check.py` and `FORMAT.md` for the primitive system. Neither proof checking nor generation uses Lean.

```sh
g++ -O3 -std=c++17 leanless/strict.cpp -o strict
./strict certs/narrow/reveals.goal certs/narrow/reveals.lk
./strict certs/narrow/anchor_separate.goal certs/narrow/anchor_separate.lk
python3 -m leanless.controls
```

For a negative control substitute `certs/wphp.goal` for either supplied goal. The checker must reject the final sequent. The primitive calculus allows cuts, earlier sequents, expression sharing and explicit keep lists. It rejects both summation instructions.

## Two ways of making the proof smaller

**Change the mathematics.** The companion draft `WPHP-Two-shears.pdf` starts with totality and works back from the final contradiction. Its source is `TwoShears.tex`. The two-shear fold, the generator used once, and the list of translations are a proposed alternative argument. The draft includes bounds and coding details. It is open to mathematical review. In particular it does not supply a digital construction of all the local tables in its last sections. The two main branches are described in [Folds.md](Folds.md) and [Anchors.md](Anchors.md).

| File stem in certs/narrow | Inferences | Scope |
|---|---:|---|
| padding | 4,245 | Totality and collision in both directions |
| quarters | 30,952 | Last induction with global score estimates |
| folds | 44,722 | Last induction using one-strip and pair estimates |
| reveals | 55,308 | Last induction using per-bit comparisons and cancellation trees |
| conditioning | 29,751 | Transfer through a binary tree, including a frozen weight |
| quadratics | 27,750 | Seed positions and the two-intersection bound |
| dyadic_update, missed_word | 13,547 and 21,144 | Two extracted original diagonalization results |
| cyclic, widths, positions | 7,737, 24,210 and 30,046 | Residues, all-width interval bits and shared predecessors |
| stripes | 4,520,767 | Short counts for two partitions of one table |
| anchor_separate | 6,922,109 | Sampler at the first original seed and precision, conditional on four local hypotheses for each of three tests |

Several items include previous ones. Adding these numbers would count many inferences repeatedly. The linear comparison and the two-shear argument target the new route. The first-design application of the cyclic sampler targets the old route. The archive includes earlier versions of that application for inspection. See [Anchors.md](Anchors.md) for the numerical choices and the remaining substitutions.

**Expand the existing proof.** Six layers cover every short summation application whose weight is independent of the wide summation graphs. The conjunction of the 918 laws checks in 454,420,765 primitive steps. All 32 wide calls remain in the unrestricted stream, together with 2,169 short applications depending on them. See [SixLevels.md](SixLevels.md) and the separate large replay archives. A complete primitive solution must ultimately replace or avoid the wide construction. The old 65,464,954-inference prototype proves the counter for a generic weight. [TwoLevels.md](TwoLevels.md) records the historical first two levels and refers to the previous archives.

## Source and regeneration

The small research archive includes the LK source snapshot and its changes relative to the upstream revision listed in [SixLevels.md](SixLevels.md). There is no need to apply the patch to this copy. The top-level LK README and scripts in the original project concern that project's extended proofs. Use the instructions on this page for the new experiments.

A clean rebuild can be performed in a separate copy of the source tree. Put the LK sources in a fresh directory, omitting the generated `certs/narrow` files. Keep the upstream `certs/*.goal` files. Run

```sh
python3 -m leanless.anchor_rebuild
```

This also emits intermediate proofs and audits several variants, so allow a few GB of disk and time for Python checks. The already supplied literal files suffice for independent verification. A separate clean build of the prerequisites and the final `paid separate` case reproduced the supplied main proof byte for byte. The full sequence including every variant has not been timed in one uninterrupted run.

For finite checks of the mathematical identities run

```sh
python3 -m leanless.field_test
python3 -m leanless.anchor_tests
```

The second command includes the earlier XOR proposal and the cyclic variant. The finite checks exercise identities and indexing. Only the files with separate goals and LK derivations make formal claims.

To rebuild the research paper run `pdflatex TwoShears.tex` with a standard TeX Live installation. The optional running headers use `python3 paper_overlay.py TwoShears.pdf decorated.pdf` and require pypdf and ReportLab.

# The weak pigeonhole principle and unbounded primes

[![Primitive WPHP](https://github.com/coharuhi/idelta0-primes/actions/workflows/primitive.yml/badge.svg)](https://github.com/coharuhi/idelta0-primes/actions/workflows/primitive.yml)

**[The relativized weak pigeonhole principle and unbounded primes (v2, PDF)](paper/idelta0-primes-v2.pdf)** · [LaTeX source](paper/idelta0-primes-v2.tex) · [Hexagon v1](https://hexagonmath.org/2612.01688v1)

The 22-page revision gives the moving-digit proof for a free relation, including the quantitative bound, unbounded primes, four squares and the Frege consequences. Section 11 explains how the argument differs from the partial LK formalization.

**[The moving digit (technical companion, PDF)](cells/Moving-digit/Moving-digit.pdf)** · [LaTeX source](cells/Moving-digit/Moving-digit.tex) · [LK progress and short check](cells/README.md)

**[One shear per section (PDF)](idelta0-primes-proof.pdf)** · [Markdown](idelta0-primes-proof.md) · [LaTeX](lk/leanless/OneShear.tex) · [Two numbers for a fold (PDF)](two-numbers.pdf) · [Addendum source](lk/leanless/Label.tex)

**[Replay the full LK proof](primitive/README.md)** · [Verification guide (PDF)](primitive/guide.pdf) · [Exact statement](lk/certs/wphp.goal) · [Lean project](lean/) · [Earlier paper with arithmetic applications](revision-17/idelta0-primes-proof.pdf)

## Doubling with a free relation

Assume every input below $2n$ is related to at least one output below $n$, with $n>0$. Two distinct inputs share an output. The relation $R$ can be many-valued and can occur in bounded induction.

The **cell argument** counts distinct holes in a block up to a cutoff $K$. If the count is $a$, a digit $x_j<K^2$ tests whether $(K-a)^2\le x_j$. At the next round that digit becomes a condition on the holes and the next digit takes over the test. Section 1 of the [revised paper](paper/idelta0-primes-v2.pdf) illustrates the transition with four digits. Sections 3 and 4 prove the merge estimate and use it to reduce doubling to the sampling lemma.

**LK translation in progress.** The new argument has [checked components](cells/README.md), including the [moving-digit decoder's missed edit](cells/Moving-digit/reader/README.md). A [literal strict proof](cells/transfer/neighbours/README.md) packs the other outputs of a free seed row into one code and checks the arithmetic lookup for every assignment. The moving-digit final induction proves WPHP from an explicit hypothesis. A [second conditional proof](cells/transfer/unshift/README.md) goes from local table conditions to a contradiction in 2,062,382 trimmed strict inferences. It remains to construct these tables from the original pigeon relation and prove their conditions. Run `bash cells/transfer/replay.sh unshift` for this proof or `bash cells/check.sh` for the earlier offline checks.

The **complete digital proof** follows the earlier argument with revised counting constructions. The [strict checker](lk/leanless/orbit/linecheck.cpp) replays 115,472,649 ordinary LK inferences, including 2,948 bounded inductions. A second [set-sequent proof](primitive/set/Calculus.md) uses 42,463,810 inferences. Neither relies on a summation rule. The [workflow](.github/workflows/primitive.yml) checks both streams from a pinned data commit against the published goal, independently of Lean. The large files live on the [certificate branch](https://github.com/coharuhi/idelta0-primes/tree/wphp-certificates/certificates).

The inference counts use shared formula syntax and reusable sequents. The [expanded symbol counts](primitive/size/README.md) are enormous. A single formula in the set proof would occupy about $2.17\times10^{241}$ symbols without sharing.

The earlier [one-shear argument](idelta0-primes-proof.pdf) moves all sections of a fold in one common direction. In a pairwise overlap, the difference between the two moves is uniform. A second simplification reads a whole row of words from one column of field values. The [addendum](two-numbers.pdf) shortens the labels further. This route has [separate auxiliary proofs](primitive/README.md#what-to-audit), including a [512-level counter](primitive/size/COUNTER.md). Its complete formalization is open. The [proof size estimate](primitive/SIZE.md) is a projection for that route.

## Earlier paper and formalization

[Revision 17 (PDF)](revision-17/idelta0-primes-proof.pdf) · [Markdown](revision-17/idelta0-primes-proof.md) · [Lean statements](lean/STATEMENTS.md) · [Lean verification](lean/verification.txt) · [Original LK certificates](lk/) · [Exact LK statements](lk/STATEMENTS.md)

Revision 17, dated 16 December 2026, covers the quantitative theorem and the applications to primes and four squares. Section references below refer to that paper.

**[LK extraction report (PDF)](proof-extraction.pdf)** · 17 December 2026. The [report source](scripts/build-extraction.py) includes the dependency diagram. Pages 3–4 explain the summation rules and the checks completed so far. Pages 5–6 give inference, induction and cut counts before and after expansion. Pages 7–9 discuss the $T_1^i(\alpha)$ hierarchy and distinguish the [measured formulas](lk/repeated/profile.py) from bounds that require a different definition of a sum.

The main theorem concerns a binary predicate $R$ in bounded arithmetic. The theory $I\Delta_0(R)$ allows $R$ in bounded induction with parameters. Its interpretation need not have an arithmetic definition.

Write $[m]$ for the integers $0\le i<m$. Assume that each input in $[m]$ has at least one related output in $[b]$. A collision means that two distinct inputs share an output.

* **Doubling.** For $b>0$, any such relation from $[2b]$ into $[b]$ has a collision.
* **Quantitative bound.** For each fixed natural number $a$, put $H=\lfloor\log_2 X\rfloor$ with $X\ge2$. If there is no collision, then

$$
H^a m\le (H^a+1)b.
$$

The parameter $X$ is independent of $m$ and $b$. Setting $X=4$ and $a=1$ gives doubling. The [first-order statements](lean/BoundedPrimes/Relativized/Targets.lean) and [proofs](lean/BoundedPrimes/Relativized/Main.lean) use Foundation's proof relation.

## Arithmetic consequences

Interpreting $R$ by any bounded arithmetic formula with parameters validates [every expanded induction instance](lean/BoundedPrimes/Relativized/Interpretation.lean). This [recovers the original arithmetic schemas](lean/BoundedPrimes/Relativized/Recovery.lean) in $I\Delta_0$. Both applications use that specialization.

| Result in $I\Delta_0$ | Lean declaration |
| --- | --- |
| Quantitative weak pigeonhole schema | [pigeon_idelta0](lean/BoundedPrimes/PigeonSchema.lean) |
| Doubling schema | [double_pigeonhole_idelta0](lean/BoundedPrimes/PigeonSchema.lean) |
| For every $x$ there is a prime above $x$ | [unbounded_primes_idelta0](lean/BoundedPrimes/UnboundedPrimes.lean) |
| For $x\ge6$ there is a prime $p$ with $x<p\le x^{11}$ | [prime_bound_idelta0](lean/BoundedPrimes/PrimeStatements.lean) |
| Every natural number is a sum of four squares | [four_squares_idelta0](lean/BoundedPrimes/FourSquares/Main.lean) |

The prime-gap argument (§1.2) produces a bounded injection from $9xH$ objects into $8xH$ slots, where $H=\lfloor\log_2 x\rfloor$. The arithmetic bound at precision 9 excludes it. Doubling also suffices by applying the injection to each coordinate of an eight-tuple. The [four-square argument](lean/BoundedPrimes/FourSquares/) (§9.5) uses precision 6 to rule out a routing from $6p$ inputs into $5p$ slots for an odd prime $p$.

## Earlier LK formats

The original [relativized doubling and arithmetic primes certificates](lk/STATEMENTS.md) use one-sided LK with arithmetic axioms, bounded induction and two summation macros. The text keeps the graph abbreviations `S` and `G` and the derived inferences `sum` and `wide`. The [inference and induction counts](lk/README.md#replay-results) are **before expansion**.

The macros let the proof reuse a bounded prefix-sum construction whose longer version takes $2^{42}$ growth steps. Each inference supplies a conditional theorem for a bounded weight formula. [Lean proves both schemas](lean/BoundedPrimes/LK/Provability.lean) in the two theories. The [LK admissibility argument](lk/admissibility.md) explains how to eliminate them. Lean does not verify the expansion of a certificate or the checker programs.

The [factored certificates](lk/FACTORED.md) include all five underlying proofs and the derivation of the two theorems. Their [verifier](lk/factored_check.py) checks general bounded definitions and substitution without any summation rule. The [LK workflow](.github/workflows/lk.yml) builds and verifies the proofs independently of Lean.

The [original expansion](lk/REPEATED.md) contains a depth-42 construction that is impractical to replay literally. The new [primitive derivation of doubling](lk/leanless/orbit/README.md) replaces it. The standalone arithmetic primes conclusion still uses the older formats.

## Reading revision 17

1. **The missed update (§4).** The [update lemma](lean/BoundedPrimes/Relativized/Update.lean) supplies a change that the decoder cannot realize.
2. **Approximate averages (§§5–6).** Local decoding and two generator passes give [uniform averaging trees](lean/BoundedPrimes/Relativized/Supply.lean). Section 6.4 spells out the substitution order for predicates containing $R$.
3. **Mixing and projection (§§7–8).** A walk using four shears and four bit flips has a [uniform spectral gap](lean/BoundedPrimes/Relativized/Gap.lean). [Projections](lean/BoundedPrimes/Relativized/Projections.lean) discard one block of bits at a time.
4. **Target intervals (§9).** [Bounded induction](lean/BoundedPrimes/Relativized/Intervals.lean) controls each projected preimage. At the root the identity projection gives the [model inequality](lean/BoundedPrimes/Relativized/Pigeonhole.lean).

## What was checked

The [proof guide](lean/BoundedPrimes/Relativized/) traces the common argument. [Foundation](https://github.com/FormalizedFormalLogic/Foundation) supplies first-order soundness and completeness. The [original verification record](lean/verification.txt) covers 1,556 audited declarations. The [extended audit](lean/Audit.lean) includes 17 additional results on the summation schemas. Nanoda independently checked a fresh export of ten principal conclusions and their 16,242 declarations in total. The [CI audit](lean/CI/MainAxioms.lean) checks that the prime and four-square results actually use the general theorem.

Independent review of the statements and exposition is welcome. The Lean results concern first-order provability. Section 11 discusses the Paris–Wilkie translation and the dependence of Frege depth on the fixed exponent. The Lean project does not verify that translation or the standalone LK checkers.

Run `cd lk` followed by `python3 prove.py` to generate and check both proofs offline from source. Add `--emit` to keep the proof text with macros. [A short example](lk/example.py) shows how the tactics work.

## Rebuilding and earlier versions

Compile [Moving-digit.tex](cells/Moving-digit/Moving-digit.tex) twice with pdfLaTeX to rebuild the cell argument. Run `bash scripts/build-paper.sh` from the repository root with pdfLaTeX, Latin Modern and standard LaTeX extras installed to build the one-shear paper, its addendum and the verification guide. Use `python3 scripts/paper-markdown.py` with Pandoc 3 to refresh the GitHub reading copy. The [historical build script](revision-17/build-paper.sh) rebuilds the earlier paper. For Lean, see the [build instructions](lean/README.md).

The [arithmetic development at revision 15](https://github.com/coharuhi/idelta0-primes/tree/407e1e2a7ff02eb3468795e101c63779f3cce069) and the [separate relativized draft](https://github.com/coharuhi/idelta0-primes/blob/d229beb49a72dd037a1f838cb9b1bbb6527f63ca/relativized-wphp.pdf) remain available in the history. The [earlier sieve note](earlier-sieve-note/) records a preliminary approach.

## How this was produced

The earlier drafts were written by an AI model (OpenAI GPT-6.3 Astra) over a long autonomous session, with review rounds by another AI model (Anthropic's Claude) relayed by the repository owner. The simplified draft and the new checker work were also developed with AI assistance. The project welcomes independent human review.

## Selected references

The [full bibliography](revision-17/idelta0-primes-proof.md#references) includes the mathematical sources and the software used to formalize and check the proof.

- J. B. Paris, A. J. Wilkie, A. R. Woods. *Provability of the pigeonhole principle and the existence of infinitely many primes.* JSL 53 (1988).
- A. Atserias. *Improved bounds on the weak pigeonhole principle and infinitely many primes from weaker axioms.* TCS 295 (2003).
- E. Jeřábek. *Approximate counting in bounded arithmetic.* JSL 72 (2007); *Approximate counting by hashing in bounded arithmetic.* JSL 74 (2009).
- J. Buresh-Oppenheim, P. Beame, T. Pitassi, R. Raz, A. Sabharwal. *Bounded-depth Frege lower bounds for weaker pigeonhole principles.* SICOMP 34 (2004).

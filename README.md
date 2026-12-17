# The relativized weak pigeonhole principle and unbounded primes

**[Read the paper (PDF)](idelta0-primes-proof.pdf)** · [Markdown](idelta0-primes-proof.md) · [Lean 4 project](lean/) · [Lean statements](lean/STATEMENTS.md) · [Lean verification](lean/verification.txt) · [LK certificates with macros](lk/) · [Exact LK statements](lk/STATEMENTS.md)

**Research draft · Revision 17 · 16 December 2026**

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

## What is in the proof text?

**The full certificates are not pure LK proofs.** The [relativized doubling and arithmetic primes certificates](lk/STATEMENTS.md) use one-sided LK with arithmetic axioms, bounded induction and two summation macros. The text keeps the graph abbreviations `S` and `G` and the derived inferences `sum` and `wide`. The [inference and induction counts](lk/README.md#replay-results) are **before expansion**.

The macros let the proof reuse a bounded prefix-sum construction whose longer version takes $2^{42}$ growth steps. Each inference supplies a conditional theorem for a bounded weight formula. [Lean proves both schemas](lean/BoundedPrimes/LK/Provability.lean) in the two theories. The [LK admissibility argument](lk/admissibility.md) explains how to eliminate them. Lean does not verify the expansion of a certificate or the checker programs.

The [factored certificates](lk/FACTORED.md) include all five underlying proofs and the derivation of the two theorems. Their [verifier](lk/factored_check.py) checks general bounded definitions and substitution without any summation rule. The [LK workflow](.github/workflows/lk.yml) builds and verifies the proofs independently of Lean.

The [primitive expansion and its limits](lk/REPEATED.md) give a third way to inspect the proof. A small program describes the primitive inferences, with an index for looking up a single step of the expanded proof. Two depth-17 arithmetic summations have been replayed one inference at a time. The depth-42 case and the two final proofs have been checked in compressed form. Even with sharing and a [shorter summation range](lk/REPEATED.md#a-shorter-summation-range), the present expansion is much too long for a complete literal replay. The Lean metaproof is independent of these programs.

## Reading the proof

1. **The missed update (§4).** The [update lemma](lean/BoundedPrimes/Relativized/Update.lean) supplies a change that the decoder cannot realize.
2. **Approximate averages (§§5–6).** Local decoding and two generator passes give [uniform averaging trees](lean/BoundedPrimes/Relativized/Supply.lean). Section 6.4 spells out the substitution order for predicates containing $R$.
3. **Mixing and projection (§§7–8).** A walk using four shears and four bit flips has a [uniform spectral gap](lean/BoundedPrimes/Relativized/Gap.lean). [Projections](lean/BoundedPrimes/Relativized/Projections.lean) discard one block of bits at a time.
4. **Target intervals (§9).** [Bounded induction](lean/BoundedPrimes/Relativized/Intervals.lean) controls each projected preimage. At the root the identity projection gives the [model inequality](lean/BoundedPrimes/Relativized/Pigeonhole.lean).

## What was checked

The [proof guide](lean/BoundedPrimes/Relativized/) traces the common argument. [Foundation](https://github.com/FormalizedFormalLogic/Foundation) supplies first-order soundness and completeness. The [original verification record](lean/verification.txt) covers 1,556 audited declarations. The [extended audit](lean/Audit.lean) includes 17 additional results on the summation schemas. Nanoda independently checked a fresh export of ten principal conclusions and their 16,242 declarations in total. The [CI audit](lean/CI/MainAxioms.lean) checks that the prime and four-square results actually use the general theorem.

Independent review of the statements and exposition is welcome. The Lean results concern first-order provability. Section 11 discusses the Paris–Wilkie translation and the dependence of Frege depth on the fixed exponent. The Lean project does not verify that translation or the standalone LK checkers.

Run `cd lk` followed by `python3 prove.py` to generate and check both proofs offline from source. Add `--emit` to keep the proof text with macros. [A short example](lk/example.py) shows how the tactics work.

## Rebuilding and earlier versions

Run `bash scripts/build-paper.sh` in the repository root with Pandoc 3, pdfLaTeX, Latin Modern and the standard TeX Live LaTeX extras installed. The [Markdown paper](idelta0-primes-proof.md) is the sole source for the PDF. For Lean, see the [build and verification instructions](lean/README.md).

The [arithmetic development at revision 15](https://github.com/coharuhi/idelta0-primes/tree/407e1e2a7ff02eb3468795e101c63779f3cce069) and the [separate relativized draft](https://github.com/coharuhi/idelta0-primes/blob/d229beb49a72dd037a1f838cb9b1bbb6527f63ca/relativized-wphp.pdf) remain available in the history. The [earlier sieve note](earlier-sieve-note/) records a preliminary approach.

## How this was produced

The drafts were written by an AI model (OpenAI GPT-6.3 Astra) over a long autonomous session, with review rounds by another AI model (Anthropic's Claude) relayed by the repository owner. The project welcomes independent human review.

## Selected references

The [full bibliography](idelta0-primes-proof.md#references) includes the mathematical sources and the software used to formalize and check the proof.

- J. B. Paris, A. J. Wilkie, A. R. Woods. *Provability of the pigeonhole principle and the existence of infinitely many primes.* JSL 53 (1988).
- A. Atserias. *Improved bounds on the weak pigeonhole principle and infinitely many primes from weaker axioms.* TCS 295 (2003).
- E. Jeřábek. *Approximate counting in bounded arithmetic.* JSL 72 (2007); *Approximate counting by hashing in bounded arithmetic.* JSL 74 (2009).
- J. Buresh-Oppenheim, P. Beame, T. Pitassi, R. Raz, A. Sabharwal. *Bounded-depth Frege lower bounds for weaker pigeonhole principles.* SICOMP 34 (2004).

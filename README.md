# The relativized weak pigeonhole principle and unbounded primes

**[Read the paper (PDF)](idelta0-primes-proof.pdf)** · [Markdown](idelta0-primes-proof.md) · [Lean 4 project](lean/) · [Lean statements](lean/STATEMENTS.md) · [Lean verification](lean/verification.txt) · [LK proofs](lk/) · [Exact LK statements](lk/STATEMENTS.md)

**Research draft · Revision 16, citation update · 13 December 2026**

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

The prime-gap argument (§1.2) produces a bounded injection from $9xH$ objects into $8xH$ slots, where $H=\lfloor\log_2 x\rfloor$. The arithmetic bound at precision 9 excludes it. The [four-square argument](lean/BoundedPrimes/FourSquares/) (§9.5) uses precision 6 to rule out a routing from $6p$ inputs into $5p$ slots for an odd prime $p$.

## Reading the proof

1. **The missed update (§4).** The [update lemma](lean/BoundedPrimes/Relativized/Update.lean) supplies a change that the decoder cannot realize.
2. **Approximate averages (§§5–6).** Local decoding and two generator passes give [uniform averaging trees](lean/BoundedPrimes/Relativized/Supply.lean). Section 6.4 spells out the substitution order for predicates containing $R$.
3. **Mixing and projection (§§7–8).** A walk using four shears and four bit flips has a [uniform spectral gap](lean/BoundedPrimes/Relativized/Gap.lean). [Projections](lean/BoundedPrimes/Relativized/Projections.lean) discard one block of bits at a time.
4. **Target intervals (§9).** [Bounded induction](lean/BoundedPrimes/Relativized/Intervals.lean) controls each projected preimage. At the root the identity projection gives the [model inequality](lean/BoundedPrimes/Relativized/Pigeonhole.lean).

## What was checked

The [proof guide](lean/BoundedPrimes/Relativized/) traces the common argument. [Foundation](https://github.com/FormalizedFormalLogic/Foundation) supplies first-order soundness and completeness. The local verification replayed 1,556 audited declarations. Nanoda independently checked a fresh export of ten principal conclusions and their 16,242 declarations in total. The [CI audit](lean/CI/MainAxioms.lean) checks that the prime and four-square results actually use the general theorem.

Independent review of the statements and exposition is welcome. The Lean results concern first-order provability. Section 11 discusses the Paris–Wilkie translation and the dependence of Frege depth on the fixed exponent. The Lean project does not verify that translation or the standalone LK checkers.

The [standalone LK proofs](lk/) start with **relativized WPHP** in $I\Delta_0(R)$, the $2n$-to-$n$ result for an arbitrary binary relation. A separate certificate proves unbounded primes and the $x^{11}$ bound in $I\Delta_0$. See the [exact statements](lk/STATEMENTS.md) and [verification commands](lk/README.md#quick-start). Both certificates share subproofs and use two [derived rules for bounded summation](lk/admissibility.md).

Run `cd lk` followed by `python3 prove.py` to generate and check both proofs offline from source. Add `--emit` to keep the inspectable LK text. [A short example](lk/example.py) shows how the tactics work.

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

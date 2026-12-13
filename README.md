# Unbounded primes by bounded induction

**[Read the paper (PDF)](idelta0-primes-proof.pdf)** · [Markdown](idelta0-primes-proof.md) · [Lean 4 project](lean/) · [Formal statements](lean/STATEMENTS.md)

**Research draft · Revision 15 · 13 December 2026**

The paper gives a proposed proof in $I\Delta_0$ that for every $x\ge 6$ there is a prime $p$ with $x<p\le x^{11}$. In particular,

$$
I\Delta_0 \vdash \forall x\,\exists p\,(x < p \land \mathrm{Prime}(p)).
$$

The main step is a weak pigeonhole principle. Write $[m]$ for the set of integers $i$ with $0\le i < m$. For each fixed bounded formula with parameters, $I\Delta_0$ proves that it cannot define an injection $[2X]\to[X]$ for $X>0$. More generally, fix a natural number $a$ and put $H=\lfloor\log_2 X\rfloor$ for $X\ge 2$. If the formula defines an injection $[m]\to[b]$, then

$$
H^a m\le (H^a+1)b.
$$

There is no further restriction on $m$ or $b$. The formula and $a$ index the schema externally.

## What Lean checks

The proof works in arbitrary models of bounded induction, then uses [Foundation](https://github.com/FormalizedFormalLogic/Foundation)'s formalized completeness theorem to establish first-order provability. Section 10 of the paper gives the correspondence with Lean.

| Result | Lean declaration |
| --- | --- |
| Unbounded primes | [`unbounded_primes_idelta0`](lean/BoundedPrimes/UnboundedPrimes.lean) |
| The same sentence with primality expanded | [`primes_expanded`](lean/BoundedPrimes/PrimeStatements.lean) |
| A prime in $(x,x^{11}]$ for $x\ge 6$ | [`prime_bound_idelta0`](lean/BoundedPrimes/PrimeStatements.lean) |
| Quantitative weak pigeonhole schema | [`pigeon_idelta0`](lean/BoundedPrimes/PigeonSchema.lean) |
| A collision for a total bounded relation from $[2b]$ into $[b]$ for $b>0$ | [`double_pigeonhole_idelta0`](lean/BoundedPrimes/PigeonSchema.lean) |

The [Lean workflow](.github/workflows/lean.yml) builds the project for changes under `lean/` and [audits the principal theorems](lean/CI/MainAxioms.lean). The [verification log](lean/verification.txt) records the kernel replay and axiom checks. Independent review is still needed to check the definitions against the intended mathematics and the exposition against the formal proof.

## The relativized weak pigeonhole principle

**[Read the separate research draft (PDF)](relativized-wphp.pdf)** · Revision 1 · 13 December 2026

The draft proposes a proof of the weak pigeonhole principle in $I\Delta_0(R)$, where $R$ is a new binary relation symbol and bounded induction may use $R$. It treats $2n$ pigeons and $n$ holes first, then considers smaller surpluses and the consequences for constant-depth Frege proofs.

[Main.lean](lean/BoundedPrimes/Relativized/Main.lean) proves both unrestricted first-order statements on this branch. [Recovery.lean](lean/BoundedPrimes/Relativized/Recovery.lean) derives the original arithmetic schemas with their existing types. The [proof guide](lean/BoundedPrimes/Relativized/) explains the differences from the draft and links to the [verification record](lean/BoundedPrimes/Relativized/verification.txt). The draft's propositional consequences remain outside the Lean formalization.

## Lagrange’s four-square theorem

The [four-squares proof](lean/BoundedPrimes/FourSquares/) uses the same weak pigeonhole theorem to show that $I\Delta_0$ proves every natural number is a sum of four squares. [Main.lean](lean/BoundedPrimes/FourSquares/Main.lean) gives both the usual sentence and a version with every witness bounded by $n$.

## Reading the argument

1. **Prime gaps (§1.2).** The [Paris–Wilkie–Woods reduction](lean/BoundedPrimes/PrimeCompression.lean) turns the absence of primes in $(a,a^{11}]$ for $a\ge 6$ into an injection of $9aH$ objects into $8aH$ slots, where $H=\lfloor\log_2 a\rfloor$.
2. **The missed update (§4).** The [update lemma](lean/BoundedPrimes/Update.lean) shows that a bounded-definable decoder cannot support every one-word change. A change it misses supplies a message that the decoder cannot represent.
3. **Approximate averages (§§5–6).** Local list decoding and a Nisan–Wigderson generator turn this message into [averaging trees](lean/BoundedPrimes/UniformCounting.lean). The [decoder](lean/BoundedPrimes/SingleDecoder.lean) must be fixed before the message is chosen.
4. **Mixing and projection (§§7–8).** A walk using four XOR shears and four bit flips has a [uniform spectral gap](lean/BoundedPrimes/SpectralGap.lean). [Projections](lean/BoundedPrimes/ProjectionTotal.lean) discard one block of bits at a time.
5. **Target intervals (§9).** [Induction on intervals](lean/BoundedPrimes/IntervalInduction.lean) bounds the density of each projected inverse image. At the root the projection is the identity, which gives the [pigeonhole bound](lean/BoundedPrimes/WeakPigeonhole.lean).

## Rebuilding the paper

Run `bash scripts/build-paper.sh` from the repository root with Pandoc 3, XeLaTeX, the Latin Modern fonts and the standard TeX Live LaTeX extras installed. The script typesets [the Markdown source](idelta0-primes-proof.md) twice to resolve page references. It requires no Lean build.

The [earlier sieve note](earlier-sieve-note/) records a preliminary approach. The superseded hashing proof and its depth and mixing supplement remain in the Git history at `8bda35f`.

## How this was produced

The drafts were written by an AI model (OpenAI GPT-6.3 Astra) over a long autonomous session, with review rounds by another AI model (Anthropic's Claude) relayed by the repository owner. No human expert has checked the argument yet.

## References

- J. B. Paris, A. J. Wilkie, A. R. Woods. *Provability of the pigeonhole principle and the existence of infinitely many primes.* JSL 53 (1988).
- A. Atserias. *Improved bounds on the weak pigeonhole principle and infinitely many primes from weaker axioms.* TCS 295 (2003).
- E. Jeřábek. *Approximate counting in bounded arithmetic.* JSL 72 (2007); *Approximate counting by hashing in bounded arithmetic.* JSL 74 (2009).
- J. Buresh-Oppenheim, P. Beame, T. Pitassi, R. Raz, A. Sabharwal. *Bounded-depth Frege lower bounds for weaker pigeonhole principles.* SICOMP 34 (2004).

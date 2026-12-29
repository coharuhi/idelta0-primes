# From local witnesses to identifying evaluations

[Exact goal](statement.goal) · [Statement audit](../audit_route.py) · [Proof generator](../route.py) · [Paper](../../Moving-digit/Moving-digit.pdf)

**One checked strict LK proof now connects these steps.** The hypotheses describe finite tables by a single free binary relation. Given the pointwise witnesses, the conclusion identifies either one good short target or more than $r$ good long slices. In particular there is no assumption that a biased test exists or that there are enough good slices.

The binary relation in this theorem is used to represent local data. The theorem does not construct these data from the original pigeon-to-hole relation. It does not yet turn the identifying evaluations into a description contradicting a missed edit. It is not a new unconditional proof of WPHP.

## The chain

1. [Insert one representative](../packing/README.md) to compare the two clipped quadratic scores.
2. [Count successful digits](../mask/README.md) and select one common mask for the sample.
3. [Use the final quotients and induct on unmasked counts](../drift/README.md) to find a directed change on a single tick. The proof uses each mask locally.
4. [Free a row and pair the partial seed lists](../freed/README.md) to find an unbalanced choice on the long or short domain.
5. [Derive the agreement estimate and isolate a target](../isolate/README.md) by bounded minimization. A list of competing polynomials need never be stored.
6. [Convert the excess to correct predictions](../slices.py) and count the slices where the target is good and an evaluation isolates it.

The last step can also be run separately with the case name `slices`. Its [goal](../slices/statement.goal) assumes the disjunction obtained at step 4, and its [audit](../audit_slices.py) checks this exact input.

## Reading the extra premises

Keep the parameters of step 4. Write $b$ for its short error in counts (called $d$ on that page). The degree bound is now called $d$. Take $2\le p$, $d\le p$, $2pPd<b^2$ and $pr\le b$, where $P=p^2$. The numerical parameters after $X,H$ are

$$
 K,N,A,J,w,E,T,b,m,l,d,\mathrm{base},\mathrm{stride},r .
$$

The first ten have the meanings in steps 1–4. A prediction table with number $z$ has offset $o=\mathrm{base}+z\cdot\mathrm{stride}$. The theorem requires the following local properties of each indicated table.

* Apply the [root and agreement label conditions](../isolate/README.md#two-pointwise-hypotheses) at $o$. The target has index zero. A competitor is active only if it has a root. In an application set the root flag of the target itself to false.
* A slice compares test rows $f,h$ starting at $s$. For every $t<P$ the bits $R(f,s+t),\neg R(h,s+t)$ are dominated by the target correctness bits at $t,P+t$, in one of the two orders. The actual choice predictions give equality after ordering.

For a short mark $R(m+i+1,g)$, $i<T$, $g<X$, use tables $2(iX+g)$ and $2(iX+g)+1$ with $s=0$ and ordered pairs $(g,g+2)$ and $(g+3,g+1)$ respectively. For a long mark $R(l,k)$, $k<X$, use table $2TX+kp+y$ at each $y<p$ with $s=yP$ and pair $(k,k+P)$.

## Conclusion

A slice is certified if the target has at least $P+b$ correct predictions and some evaluation point has no good competitor coinciding with it. Both conditions are bounded formulas using the score counters in the theorem. Either one of the marked short pairs has a certified slice, or a marked long pair has more than $r$ certified slices.

For each slice let $x,y$ be the two test counts and $a$ the target score. Summing the pointwise comparison gives $P+x\le y+a$. A short excess $x>y+2b$ therefore suffices. For a long test, on each slice we have $x\le y+b+P I$, where $I$ indicates certification. A good target automatically has an isolating evaluation by step 5. Writing $G$ for the sum of the indicators, the long excess gives $2pb<pb+PG$. Thus $G>r$ since $pr\le b$.

## Reproduction and sizes

Run from the repository root on Linux with Python 3.10+, Bash, xz and a C++17 compiler.

```bash
bash cells/transfer/replay.sh route
```

The script compiles the optional native writer if the Python development headers are installed. Otherwise it uses the Python writer. The proof checker imports neither writer. The script audits the external statement, generates the primitive lines from the two included prefix proofs, compares the generated target to the external goal, and checks the derivation. A local run including compilation took about 44 seconds. Supply a fresh path as a second argument to keep the generated proof.

| Edition | Steps | Bounded inductions | Expanded sequent symbols |
| --- | ---: | ---: | ---: |
| Generated strict | 5,149,673 | 1,079 | |
| [Trimmed strict](padded-strict.txt) | 1,746,215 | 244 | 104,674,904,988 |
| [Trimmed set](padded-set.txt) | 496,565 | 244 | 30,586,087,083 |

The generated text is 135,532,892 bytes. Both trimmed proofs use shared syntax and can reuse premises. Their largest formula has 2,722,653 symbols. The maximum quantifier depth is 221 overall and 217 for an induction matrix. Sequent totals count every formula occurrence in full and exclude rule arguments. Simply copying the trimmed strict proof at each reuse would lead to $502{,}213{,}157{,}491{,}637{,}099$ sequent symbols. This is a calculation for that particular expansion, not a lower bound. It was not replayed. The [size instructions](../packing/README.md#checking-and-size) apply to the shared editions with case name `route`.

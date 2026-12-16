# What the LK checker proves

**The two proof files retain macros.** Their final sentences contain no sum symbols. The derivations use `S`, `G`, `sum` and `wide`, so neither file is pure LK. See the [schema statements and elimination argument](admissibility.md), [Lean provability theorems](../lean/BoundedPrimes/LK/Provability.lean) and [counts before expansion](README.md#replay-results).

## Main theorem · Relativized WPHP

**If each of $2n$ inputs has at least one of $n$ outputs, two distinct inputs share an output.** Here $n>0$. An input may have many outputs.

The theory is $I\Delta_0(R)$. The binary predicate $R$ has no extra axioms and may occur in bounded induction formulas. The quantifiers range over numbers. Relativization means that the same proof works for every interpretation of $R$.

$$
\mathrm{Total}(n) := \forall x < (n + n)\ \exists y < n\ R(x,y)
$$

$$
\mathrm{Collision}(n) := \exists x < (n + n)\ \exists z < (n + n)\ \exists y < n\ (R(x,y) \land (R(z,y) \land (x \ne z)))
$$

The [WPHP goal](certs/wphp.goal) is the single sentence

$$
\forall n\ ((0 < n) \to (\mathrm{Total}(n) \to \mathrm{Collision}(n)))
$$

Run [`python3 prove.py wphp`](README.md#quick-start) to generate and check it from source. The checker requires this formula alone in the sequent selected by `end`. The [stronger logarithmic bound](../lean/BoundedPrimes/Relativized/Main.lean) is a separate Lean result.

## Application · Primes in $I\Delta_0$

The prime certificate uses arithmetic alone. It includes a proof of the required pigeonhole instance. The factor and quotient in this definition are both bounded by $p$.

$$
\mathrm{Prime}(p) := ((1 < p) \land \forall d < (p + 1)\ ((\exists t < (p + 1)\ (p = (d \cdot t))) \to ((d = 1) \lor (d = p))))
$$

[Prime bound](certs/bound.goal) · For every $a\ge 6$ there is a prime in $(a,a^{11}]$.

$$
\forall a\ ((6 \le a) \to \exists p < (a^{11} + 1)\ ((a < p) \land \mathrm{Prime}(p)))
$$

[Unbounded primes](certs/unbounded.goal) · Every number has a larger prime.

$$
\forall k\ \exists p\ ((k < p) \land \mathrm{Prime}(p))
$$

Here $a^{11}$ abbreviates eleven factors of $a$. Run `python3 prove.py` to generate both proofs and check each result and [their conjunction](certs/joint.goal) with the bound first.

## How to audit the statements

Run `python3 verify.py targets` from `lk/` with Python 3.11 or later. This quick check needs no large certificates. It compares all six displayed formulas above and the four parsed goal files with [statements.py](statements.py). [notation.py](notation.py) builds the logical syntax and typesets each expression. Only the displayed formulas are compared with this page.

For proof verification, the [C++ checker](prime_verify.cpp) also constructs the expected conclusions independently and checks the inferences. Both proofs use one-sided LK with bounded induction and [two derived summation rules](admissibility.md).

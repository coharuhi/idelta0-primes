# The proof language

Each file is ASCII text, one instruction per line. A goal file supplies the closed formula to be proved. The proof file is checked separately. Neither can load code or introduce inference rules. The primitive checker is `check.py`. The [WPHP and prime certificates](STATEMENTS.md) also use the two [derived summation rules](admissibility.md). The default replay in `verify.py` derives both rules before checking either proof.

## Read a complete proof in nine lines

The following proof establishes $\forall x\,(R(0,x)\to R(0,x))$. A matching goal file is given below.

```text
0
v 0
R 1 2
| -3 3
E 2 -4
id 3
or 1 -3 3
all 2 2 4 2
end 3
```

The first five lines declare $0,x,F=R(0,x),G=\neg F\lor F$ and $\exists x\,\neg G$. The first proof step yields the two-formula sequent $F,\neg F$. The second replaces those formulas by $G$. The third generalizes on $x$, yielding the singleton $\forall x\,G$. The last line requires proof step 3 to establish the separately supplied goal. Try changing the sign of the goal.

The matching goal declares symbols in a different order.

```text
v 0
0
R 2 1
| -3 3
E 1 -4
goal -5
```

## Syntax references

There are two sequences of references in a proof, one for syntax and one for proof steps. Both begin at 1. The files have independent syntax numbering. Only earlier references are allowed. A statement or a proof may declare additional unused syntax. The checker identifies expressions structurally, with variable names significant. It does not identify formulas merely because they are equivalent.

| Line | New syntax |
| --- | --- |
| `0` or `1` | Constant |
| `v i` | Variable with name $i$, an integer between 0 and 4095 |
| `+ a b`, `* a b` | Sum or product of two terms |
| `= a b`, `< a b`, `R a b` | Atomic formula with two term arguments |
| `\| f g` | Disjunction |
| `E x f` | Existential quantification, with $x$ a reference to a variable |

A negative formula reference is its complement. Terms always have positive references. Negating twice gives the original reference. We write $F\land G$ for $\neg(\neg F\lor\neg G)$, $F\to G$ for $\neg F\lor G$ and $\forall x F$ for $\neg\exists x\neg F$. Variables are lexically scoped. Substitution replaces only free occurrences and rejects variable capture. If a desired substitution needs renaming, the writer must arrange a fresh variable.

A goal file ends with `goal f`. The formula must have no free variables. A proof file ends with `end p`. Step $p$ must give exactly the singleton containing the target. An embedded `goal` command cannot override the target. Empty lines, comments, extra tokens and trailing instructions are rejected.

## Proof steps

A one-sided sequent is a multiset of formulas read disjunctively. Write $\Gamma,F$ for adding one occurrence of $F$. The checker stores sorted tuples, so the order is immaterial and multiplicity matters. Each line below produces one sequent. The letters $p,q$ refer to previously checked sequents. The other lower-case arguments, except the arithmetic axiom number, are references to syntax.

| Instruction | Premises | Conclusion |
| --- | --- | --- |
| `id f` | $F$ is an atom or its negation | $F,\neg F$ |
| `refl t` | $t$ a term | $t=t$ |
| `eq x s t f` | $F$ a literal, $x$ a variable | $s\ne t,\neg F[s/x],F[t/x]$ |
| `pa i x y z` | Terms, with the extra restriction in row 4 below | Arithmetic axiom $i$ |
| `ind x f` | $F$ bounded, $x$ a variable | Successor induction as given below |
| `w p f` | $\Gamma$ | $\Gamma,F$ |
| `c p f` | $\Gamma,F,F$ | $\Gamma,F$ |
| `cut p q f` | $\Gamma,F$ and $\Delta,\neg F$ | $\Gamma,\Delta$ |
| `or p f g` | $\Gamma,F,G$ | $\Gamma,F\lor G$ |
| `and p q f g` | $\Gamma,F$ and $\Gamma,G$ | $\Gamma,F\land G$ |
| `all p x f y` | $\Gamma,F[y/x]$ with fresh variable $y$ | $\Gamma,\forall x F$ |
| `ex p x f t` | $\Gamma,F[t/x]$ | $\Gamma,\exists x F$ |

For `all`, $y$ must not be free in **any** formula of the conclusion, including the quantified formula. An inference such as `cut` computes its entire context from its premises. It cannot silently discharge a spare assumption.

The administrative line `keep p q ...` retains exactly the listed sequents and renumbers them from 1. It leaves all syntax numbering alone. This makes it possible to free old proof steps. It adds no inference. Removing these lines and renumbering later proof references gives the same derivation.

## The two summation macros

A file containing any of these instructions is **not a pure LK file**. The two full certificates use all four. Their [Lean formalization](../lean/BoundedPrimes/LK/Provability.lean) proves first-order provability of the summation schemas. It does not check files or produce a primitive expansion. The upper-case instructions declare formulas and the lower-case instructions introduce singleton sequents.

| Formula declaration | Derived inference | Squarings |
| --- | --- | ---: |
| `S h B U b N t v i r F` | `sum h B U b N K i r F` | 17 |
| `G h B U b N t v i r F` | `wide h B U b N K i r F` | 42 |

$F$ is a bounded formula with distinct variables $i,r$ for the index and weight. They are bound only in $F$. The declaration applies a [defined graph](admissibility.md#4-clipping-and-application) to time $t$ and value $v$. It has formula type, so a proof uses it by reasoning about values, just as with a relational definition of division. The weight cap $K$ occurs in the theorem about the graph and is independent of its definition.

A derived inference has no local proof references. Its conclusion is the full [conditional summation theorem](README.md#what-s-and-g-mean), including the arithmetic, weight and size hypotheses as antecedents. The surrounding proof must establish any antecedents it discharges. The default verifier builds the rule patterns by replaying the five open LK templates and `certs/rules.dag`. It checks boundedness, freshness and the substitutions at each use. The [primitive checker](check.py) has no rule for these four instructions.

## Theory leaves

The core language permits $0,1,+,\cdot,<,=,R$ with a binary predicate $R$. The final primes certificate uses no $R$. The checker accepts the following open term instances. In the table $s\le t$ abbreviates $(s=t)\lor(s<t)$. For clarity, arithmetic proof writers also use the equivalent $\neg(t<s)$ in derived formulas and $s<t+1$ for bounded quantification.

| Number | Formula |
| --- | --- |
| 1 | $x+0=x$ |
| 2 | $(x+y)+z=x+(y+z)$ |
| 3 | $x+y=y+x$ |
| 4 | $x<y\to\exists z<y+1\ (x+z=y)$, with $z$ a variable fresh for $x,y$ |
| 5 | $0\le x$ |
| 6 | $0<1$ |
| 7 | $0<x\to 1\le x$ |
| 8 | $x<y\to x+z<y+z$ |
| 9 | $x\cdot0=0$ |
| 10 | $x\cdot1=x$ |
| 11 | $(xy)z=x(yz)$ |
| 12 | $xy=yx$ |
| 13 | $x<y\land 0<z\to xz<yz$ |
| 14 | $x(y+z)=xy+xz$ |
| 15 | $\neg(x<x)$ |
| 16 | $x<y\land y<z\to x<z$ |
| 17 | $x<y\lor(x=y\lor y<x)$ |

An induction line is the singleton

$$
F[0/x]\to\big((\forall x\,(F\to F[x+1/x]))\to\forall x\,F\big).
$$

Other free variables are parameters. Atomic formulas, including $R$, are bounded. The class is closed under complementation and disjunction. An existential is accepted inside a bounded formula only if its body is literally $x<t\land G$ with $x$ absent from $t$ and $G$ bounded. The dual represents a bounded universal. The checker calculates this flag on syntax construction. The general quantifier rules and cuts have no boundedness restriction.

## Scope of the comparison with Foundation

The reference points are Foundation's [one-sided LK](https://github.com/FormalizedFormalLogic/Foundation/blob/14119ba5988abb0b18853362c94f7cde76673b50/Foundation/FirstOrder/LK/Basic.lean#L59-L72), [arithmetic axioms](https://github.com/FormalizedFormalLogic/Foundation/blob/14119ba5988abb0b18853362c94f7cde76673b50/Foundation/FirstOrder/Arithmetic/PeanoMinus/Basic.lean#L14-L36) and [successor induction](https://github.com/FormalizedFormalLogic/Foundation/blob/14119ba5988abb0b18853362c94f7cde76673b50/Foundation/FirstOrder/Arithmetic/Schemata.lean#L28-L60).

This is a standalone presentation. It uses named variables, open theory instances as leaves, and the reflexivity and literal substitution presentations of equality. A formal translation into Foundation's exact Lean datatype remains to be done. The checker itself has not been formally verified. The files are meant to be easy to audit or check again in an independent implementation. Resource limits can cause a checker failure on some files, including deeply nested adversarial input.

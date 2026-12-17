# Why the two summation rules are admissible

The underlying calculus is one-sided LK with the arithmetic leaves of `FORMAT.md` and induction on bounded formulas. Regard variable names in the mathematical calculus as drawn from a countable supply. The encodings here use only names below 4096. This argument does not impose that file-format limit on a fully expanded derivation.

## 1. Substitution facts

A proof in a language with extra predicate letters can be instantiated by bounded formulas for those letters. Each argument of a letter is substituted for a designated variable in its definition. Additional parameters can be chosen fresh throughout the proof and identified with the desired terms after universal generalization. When a parameter is meant to vary under binders, use an explicit argument of the letter. Rename bound variables and eigenvariables before instantiation so that no unintended capture occurs.

Here are the syntactic details used by the argument.

* The sequent $\neg D,D$ has a derivation for every formula $D$. For a disjunction, weaken the two identities to get $\neg D_i,D_1\lor D_2$ for each $i$, then introduce the conjunction of the two negations. For $\exists x F$ start with the identity for $F[a/x]$ with $a$ fresh. Introduce the existential on one side and the dual universal on the other. Complementation interchanges the sides.
* For every $D$ there is a derivation of $s\ne t,\neg D[s/x],D[t/x]$. Literals use the equality leaf. For a disjunction, weaken the two inductive sequents, introduce the right disjunction in each and introduce the left conjunction. For an existential, use the same fresh witness on the two sides as in identity. The complement case reverses $s,t$ and uses equality symmetry. Symmetry follows by taking the literal $u=s$ in the equality leaf with a fresh $u$ and cutting against $s=s$.
* Replace each extra atom in the derivation. The previous two constructions supply the translated identity and equality leaves, with the original multiplicities. Capture-free translation commutes with substitution up to renaming. One may use the same fresh representatives in both premises of a cut. Equivalently, changes of bound names are derivable by the identity construction with matching fresh witnesses on the two sides. Arithmetic leaves are unchanged. The translation of a bounded induction matrix remains bounded, since its arithmetic guards are unchanged and all the substituted predicate bodies are bounded. The quantifier rules preserve their eigenvariable conditions by freshness. All remaining rules commute directly with replacement.

Thus the argument needs no induction over formulas in the object theory. The inductions just given describe finite operations on proofs. This applies also to a formula defining a graph even if the hypotheses asserting totality of that graph fail.

## 2. Open interval invariant

Use formal parameters $h,B,U,b,K$ and a fresh binary weight letter $W$. Write $D(m)$ for
$$
0<m\ \land\ \forall a,c\le m\ (ac=m\to 1<a\to\exists k\le a\ (k+k=a)).
$$
The nine common hypotheses $\Gamma$ are
$$
h<b,\quad B=b+1,\quad D(B),\quad
\exists z\le U\ [D(z)\land\exists w\le z\ (z+w=1+Bw\land\exists j\le z\ (w=bj+h))],
\quad 1<B,
$$
the three weight conditions below, and $0<h$. The three conditions on a relation $V(t,v)$ with cap $C$ are
$$
\forall t\,\exists v<B\ V(t,v),\quad
\forall t\,\forall x<B\ (V(t,x)\to x\le C),\quad
\forall t\,\forall x,y<B\ (V(t,x)\to V(t,y)\to x=y).
$$
Use $V=W,C=K$. Here $x\le C$ abbreviates $\neg(C<x)$.

A graph letter $P(s,t,v)$ also takes the five common parameters explicitly. Write $I(P,L,A)$ for the implication from $A<B$ to the conjunction of the following five conditions.

1. For each $s$, the three conditions just displayed hold for $V(t,v)=P(s,t,v)$ with cap $A$. These give the first three clauses.
2. A value $v<B$ at time zero equals zero.
3. For any $s,t$ and values $u,d,e<B$ satisfying $P(s,t+1,u),P(s,t,d),W(t,e)$, let $O$ abbreviate $t<s\lor\neg(t<s+L)$. Then $(O\lor u=d+e)\land(O\to u=d)$.

The template checker in `open_lk.py` decodes each address as the weight letter $W$ or one of four independent ternary graph letters. It checks the five common parameter places before removing them from each graph application. The resulting proofs are checked from scratch on these letters. In particular identity, equality, induction and the quantifier side conditions must hold on the decoded formulas. This avoids any assumption about numerical disjointness of addresses.

## 3. Finite composition

The seed template establishes $I(P_0,1,K)$ under $\Gamma$. Its graph is
$$
 P_0(s,t,v)=(s<t\to W(s,v))\land(s<t\lor v=0).
$$
The growth template establishes, under $\Gamma$,
$$
 I(P,L,A)\to I(J(P,L),hL,hA).
$$
Here $J$ is the actual bounded formula read from the first output clause of `grow.goal`. Substitution of this same formula into the full invariant gives exactly all five output clauses, as checked by both implementations. The initial formula is checked the same way. When the input graph ignores the formal $K$ argument, the free parameters of the output lie among $h,B,U,b,L,s,t,v$ apart from parameters of $W$. In particular neither $K$ nor $A$ has to be chosen as part of the graph. The additional parameter $L$ in a substituted graph is handled by the fresh-parameter convention of §1.

Let $p_0=h$ and $p_{d+1}=p_dp_d$. Define bounded graph operators by finite recursion in the metatheory,
$$
 T_0(P,L)=J(P,L),\qquad
 T_{d+1}(P,L)=T_d(T_d(P,L),p_d L).
$$
Claim that for each fixed $d$ the following implication is derivable under $\Gamma$,
$$
 I(P,L,A)\to I(T_d(P,L),p_d L,p_d A).
$$
The base is growth. For the successor, instantiate the first implication at the input, then the second at its output graph and the arguments $p_dL,p_dA$. The second output contains $p_d(p_d L)$ and $p_d(p_d A)$. The checked composition template takes precisely these two implications and concludes the required implication with $(p_dp_d)L$ and $(p_dp_d)A$. Use §1 with new parameters for any occurrences of the original length in graph definitions. The growth assumption $A<B$ remains inside the invariant at every stage. No extra bound on an intermediate product is presumed.

Use the seed and the implication at $1,K$. The checked normalization template `seal.lk` gives
$$
 I(T_d(P_0,1),p_d,p_dK).
$$
Only finitely many copies are involved. The two depths are $17$ and $42$, representing $131072$ and $4398046511104$ growth steps. No variable iteration axiom is being added to arithmetic.

### Why a fixed supply of variable names suffices

In the growth formula the old graph occurs once. At row $j$ of a tape starting at $s$, the old interval begins at $s+jL$. Bind this number to a fresh $a$ before calling the old graph. If $x,y$ are the two successive tape entries, the addition clause is

$$
\forall u<B\,\big((\exists a\le s+jL\,(a=s+jL\land P(a,t,u)))\to y=x+u\big).
$$

The invariant supplies existence and uniqueness of the old value, so this single implication suffices. The old graph sees $a,t,u$. It never sees the whole expression for the offset. When we descend another level, the new start and value replace the preceding two. Only the cutoff $t$ passes through unchanged. This explains both why the formula has one long chain and why two alternating sets of names suffice along that chain. Nested sums inside the weight have their own names for the start and value.

The same observation helps with proofs. The next layer needs the old graph at particular arguments, together with some identity and equality sequents for it. We can keep those sequents at the end of one layer and refer to their proofs at the next. The [repeated-block construction](REPEATED.md) checks the entire list of such references.

## 4. Clipping and application

Put $P_*=T_d(P_0,1)$. For an additional length $N$ define
$$
 Q_d(t,v)=\exists u\le t\ \bigl[u=t\land
 (u<N+1\to P_*(0,u,v))\land (u<N+1\lor v=0)\bigr].
$$
The clipping template applied at $L=p_d,A=p_dK$ under $\Gamma,p_dK<B,N\le p_d$ gives the three graph conditions for $Q_d$ with cap $NK$, the zero condition and the addition condition at every $t<N$. The [rule generator](derive_rules.py) writes `certs/rules.dag`. This derivation record is checked by `trace_check.py` with the rules in `schema_kernel.py`. It composes and instantiates the five proofs, using 46 bounded definitions in dependency order. The C++ replay uses the resulting patterns. The second replay in Python constructs the two summation statements directly.

### Why the weight bound is outside the graph

The same prefix graph works with every valid cap $K$. This matters even for a sum of bits. Suppose the weight is zero outside $[0,N)$ and one knows $NK<C$ for some positive $C$. When $N>0$, this gives $K<C$. When $N=0$, the inequality tells us nothing about $K$, but the weight is identically zero and we may use cap zero. Both cases yield statements about exactly the same graph. There is no change of definition to reconcile when the cases are joined.

This is why the [application code](proof/budgets/actual.py) can apply a single theorem twice. A proof with its cap universally quantified supports both instantiations by the usual quantifier rules and cut.

### Applying the two schemas

An occurrence of the surface declaration
```text
S h B U b N t v i r F
```
denotes $Q_{17}(t,v)$ with $W(i,r)$ defined by $F$. The declaration `G` uses $Q_{42}$. Only the last argument $F$ binds $i,r$. The term arguments remain outside those binders. Apply the construction recursively to nested weights, first regarding the parameters of $F$ as fresh and only then specializing them. This is a finite recursion on the syntax of the input. The definition has no access to the cap supplied by a particular proof of the summation rule. Its free variables are contained in the union of the seven term supports and the support of $F$ minus $i,r$.

For a `sum` or `wide` inference, instantiate the just-proved implication with the displayed weight and terms. The reserved variables of the rule are checked fresh for every argument. For every other inference apply §1 to the definitions. Reordering or retaining sequents changes no derivability assertion. The final closed formula contains neither abbreviation, so the resulting ordinary derivation proves precisely the original target.

This is a proof of admissibility and a description of a finite expansion. The original body counts retain the two derived rules. The [indexed expansion](REPEATED.md) gives separate counts after elimination.

## 5. What Lean verifies

**The WPHP and primes files keep both macros.** Here “pure LK” means the primitive one-sided calculus of [FORMAT.md](FORMAT.md) with its arithmetic leaves and bounded induction. The preceding sections give a mathematical transformation into that calculus. The files are checked in the extended format. The [factored replay](FACTORED.md) includes both derivations in the proof text. Its guide counts inductions for a specified copying strategy and reports primitive counts for small expansions. There is no full primitive replay.

The [Lean proof](../lean/BoundedPrimes/LK/Provability.lean) independently establishes **first-order provability of the schemas**. Given a bounded formula $W(i,r)$, possibly with number parameters, and a fixed external natural number $d$, the graph is a bounded formula. Under the eleven hypotheses in §§2–4 it satisfies the five conclusions in §4. The number parameters are universally closed. Choosing $d=17$ or $42$ gives the two rules. The proof never assumes a total summation or exponentiation function.

| Part of the rule | Lean construction or theorem |
| --- | --- |
| Power of two, rank witness and least digit position | [Places.lean](../lean/BoundedPrimes/LK/Places.lean), `places` and `read_iff` |
| Existence and comparison of coded partial sums | [Tapes.lean](../lean/BoundedPrimes/LK/Tapes.lean), `tape_exists` and `tape_compare` |
| From length $L$ to $hL$ | [Growth.lean](../lean/BoundedPrimes/LK/Growth.lean), `grow` |
| Seed, repeated composition and clipping | [Summation.lean](../lean/BoundedPrimes/LK/Summation.lean), `summation` |
| Syntax, boundedness and meaning of $Q_d$ | [Formulas.lean](../lean/BoundedPrimes/LK/Formulas.lean), `graph_bounded` and `eval_graphF` |
| Universally closed implications in both theories | [Provability.lean](../lean/BoundedPrimes/LK/Provability.lean), `sum_and_wide` and `sum_and_wide_idelta0` |

For the key growth step, a single number $c<BU$ stores the $h+1$ cumulative totals as base-$B$ digits. The rank witness supplies the necessary place values up to the last digit. Bounded induction constructs a code one digit at a time. Comparing two codes at successive times shows that only the interval containing the new index contributes a change. These arguments work in arbitrary models with possibly nonstandard $h$. First-order completeness then gives a derivation for each fixed input formula.

To reproduce the checks from the repository root with the pinned Lean dependencies installed, run

```sh
(cd lk && python3 prove.py rules --emit)
(cd lean && bash scripts/verify.sh --replay)
(cd lean && python3 scripts/check-lk-schemas.py)
```

The [comparison script](../lean/scripts/check-lk-schemas.py) checks all 42 composition equations in the replayed trace. For each of the two published patterns it replaces the depth and its matching square term together by test depths 0 and 1, expands the resulting formulas and compares them with [Lean output](../lean/scripts/LKSample.lean) for an atomic weight, up to bound variable names and in negation normal form. This is a regression test. The Lean proof applies to all external depths. It does not formalize this script, the parser, checker correctness, or the proof transformation in §1 for arbitrary input files.

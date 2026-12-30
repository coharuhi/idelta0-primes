# A public index for a long test

[Goal](statement.goal) · [Proof](../long_tests.py) · [Audit](../audit_long_tests.py) · [Free-row words](../row_pair/README.md)

The [word lemma](../row_pair/README.md) supplies a table code. Here the actual test number and its orientation are packed with it. The conclusion has the two implications used by the [slice calculation](../slices.py). The same public index works at every input.

## The reader

Use the row lemma's parameters $X=2^H$, $U=2^w$, $d,w>0$, $H\le d^3$, and a row $A$ of three digits below $d$ with $i=A(d)<H$. The powers are given by the least-positive-number formulation of the logarithm. Fix $L>0$. Three parameters $s,r,a$ give the following tables in the auxiliary relation.

* The seed bit at $(t,z)$ is $R(s+t,z)$.
* The chosen bit on input $x$ is $\beta(x)=R(r,x)$.
* Test $f<L$ accepts word $z$ if $F_f(z)=R(a+f,z)$.

There is no axiom about these tables. Their addresses can be taken disjoint. The **public** reader uses only the last table. Its arguments are an index, a bit $b$ and an input $x<U$. For $C<X^4$ and $e<2$ let

$$
 h_e=2\bigl(L(HC+i)+f\bigr)+e,\qquad M=2LHX^4 .
$$

Read the four digits by bounded search. Recover the row from the three base-$d$ digits of $i$. Use inserted bit $k=e$ if $b=0$ and $e+k=1$ if $b=1$. The reader returns $A_b(h_e,x)=F_f(T_C(x,k))$ using the [arithmetic word builder](../row_pair.py). The formula is existential, so an invalid index yields false. Uniqueness of the digits is proved by quotient and remainder, including the three coefficients of the row. The positions of the neighbouring table arguments follow the [least-cover convention](../neighbours/README.md).

The statement audit checks the free variables of the reader at an abstract key and inspects every relation atom. Only $R(a+f,z)$ occurs. The selected key may depend on the seed and on $\beta$.

## What is proved

The proof includes existence and uniqueness of the patched rows and of the word for every candidate table. It then finds **one** $C<X^4$ before quantifying over the test number $f$, the orientation and the input $x$. Both $h_0,h_1$ are below $M$.

Let $(D_0,D_1)$ be the results of $F_f$ on the generated word and its flip at $i$, interchanged if $e=1$. The predictions are $\neg A_0$ and $A_1$. Write $B_0,B_1$ for their respective agreements with $\beta(x)$. For every $x<U$ the conclusion at $h_e$ is

$$
 ((D_0\to B_0)\land(\neg D_1\to B_1))
 \ \lor\
 ((D_0\to B_1)\land(\neg D_1\to B_0)).
$$

Indeed if $\beta(x)=0$, then $A_0=D_0$ and $A_1=D_1$. If $\beta(x)=1$, the assignments are reversed. The order of the implications may change with $x$ while $h_e$ stays fixed. This is the pointwise condition for the two sums in the formal prediction argument.

## Replay

Run `bash cells/transfer/replay.sh long_tests` from the repository root. This generates 224,165 strict steps including unused arithmetic lemmas. The checker compares the result with the external statement. The [trimmed strict proof](padded-strict.txt) has 116,063 steps and 20 inductions, and the [trimmed set proof](padded-set.txt) has 52,002 steps. Maximum quantifier depths in the strict proof are 50 overall and 33 in an induction matrix.

The checked [one-use set tree](tree.txt) has 111,633 inferences. With the standard tree conversion (parameters 2 and 36), identity trimming and the strict converter in counting mode, the projection is 38,169,547 steps, 32,449,666,582 sequent tokens and 14,465,533,420 argument tokens. This is about 94 GB before framing at two bytes per token. Only the shared strict proof and the set proofs were replayed for these measurements.

# One code for all neighbours of a free row

[Statement](statement.goal) · [Proof](../neighbours.py) · [Arithmetic coding](../book.py) · [Statement audit](../audit_neighbours.py) · [Strict literal result](strict.txt)

In the [free-row argument](../../../paper/idelta0-primes-v2.pdf), the family of tests must be available before choosing the common bit rule. The bit rule can affect **which code to send**. The formula for **reading a code** must already be fixed. This proof separates the two. It also constructs the numeric words to which the bit rule is applied.

## Statement

Take positive $X,w,d$ with $H=\lfloor\log_2 X\rfloor\le d^3$. Let $U$ be the least positive number with floor logarithm $w$. Thus $U=2^w$ when this parameter is available. The formal hypothesis uses the [bounded logarithm graph](../../Two-ranks/proofs/log_total_full.goal). No total exponentiation function is assumed.

Write $B(t)=B_0+t(B_1+tB_2)$ for a triple $B$. Fix the free row $A$ and put $i=A(d)$. There are no digit restrictions on $A$ in this lemma. The auxiliary predicate $R$ supplies the background seed at $(t,B(t))$ for $t<w$ and the rule $\beta(u)=R(w,u)$. The two uses have disjoint addresses.

* For **every** triple $B$ of digits below $d$ and $x<U$ there is exactly one $u<U$ whose bit at each $t<w$ is $x_t$ when $A(t)=B(t)$ and $R(t,B(t))$ otherwise. Call this word $u_B(x)$.
* There is **one** $C<X^4$ such that, for every $j<H$ with $j\ne i$ and every $x<U$,

$$
 \operatorname{Lookup}(C,j,x)\quad\longleftrightarrow\quad
 \exists B_0,B_1,B_2<d\ \bigl(j=B(d)\land \beta(u_B(x))\bigr).
$$

For $X=2^H$ this costs at most $4H$ bits. The conclusion leaves $i$ available for the test to insert its own bit. The lookup uses only $X,U,w,d,A,C,j,x$. The audit reconstructs the closed statement, checks the bounded core and traverses the lookup formula to exclude any occurrence of $R$.

## How to read the code

Recover $B$ from the three base-$d$ digits of $j$. Choose the lexicographically least pair $a,b<w$ covering every position where the two rows agree. The [quadratic design](../design.py) gives such a pair and bounded minimization fixes it independently of the seed. Read the base-16 digit of $C$ at $j$, then read bit $x_a+2x_b$ of that digit.

When there are two intersections the pair is in increasing order. With fewer intersections the proof allows a spare or repeated position where the paper pads with a constant zero. For each of the four patterns the table records whether **some** input with that pattern gives a positive output. Inputs with the same pattern give the same entire patched word. Thus a spare input has no effect on the actual answer, and impossible patterns can be assigned zero. Both implications in the displayed equivalence are proved for the arithmetic lookup itself.

## Why the code fits

The proof imports the arithmetic derivations of the logarithm laws from the beginning of [the capacity proof](../inputs/capacity.lk.xz). The strict checker rechecks those inferences. The first positive number of logarithm $k+1$ is twice the first of logarithm $k$, by division by two and minimality.

For width $e=1$ or $4$, let $r$ be the first number of logarithm $k$. A prefix of $k$ digits is coded by $z<r^e$. Append digit $v<2^e$ by taking $z+r^e v<(2r)^e$. The induction keeps the divisibility of $r^e$ by $2^e p^e$ for each earlier place $p$. This preserves every earlier digit. A separate bounded induction shows that equal bits below $k$ force equal remainders modulo $r$, which gives uniqueness of the patched word.

## Replay

From the repository root on 64-bit Linux with Python 3.10+, Bash, xz and a C++17 compiler, choose one of the following commands.

```bash
bash cells/transfer/neighbours/check.sh
bash cells/transfer/neighbours/check.sh --literal
```

The first generates and checks the raw strict proof against the external statement. The second expands the [saved tree](tree.lk.xz) directly into the [strict literal checker](../../Two-ranks/literal/flatcheck.cpp). The checker reads the target expanded separately by the audit. Every premise is consumed once and all formulas and rule arguments are written out in full. The stream goes through a pipe. The expansion and check took 46 seconds on one development machine, excluding compilation.

| Edition | Inferences | Bounded inductions | Sequent symbols |
| --- | ---: | ---: | ---: |
| [Trimmed strict with reuse](padded-strict.txt) | 100,656 | 18 | 902,722,696 |
| [Trimmed set with reuse](padded-set.txt) | 44,580 | 18 | 336,789,643 |
| [Set tree before trimming identities](tree.txt) | 77,692 | 18 | 953,135,709 |
| [Literal strict tree](strict.txt) | 4,979,942 | 18 | 3,858,611,222 |

The literal tree has another 1,618,635,821 symbols in rule arguments. The trimmed strict proof has maximum quantifier depth 37. Its largest induction matrix has 141,200 symbols and depth 33. With `ORBIT_TOOLS` set as in the [upstream rebuild](../../Two-ranks/README.md#rebuild-from-the-arithmetic-project), run `bash cells/transfer/neighbours/check.sh --rebuild` to regenerate both trimmed editions and compare the tree byte for byte.

The [whole-word proof](../row_pair/README.md) now uses this lemma to verify the generated word and its flip. The remaining interpretation in the [combined contradiction](../unshift/README.md) includes the encoding of the test, free row and orientation, the field predictions and the cell predicates in the original pigeon relation.

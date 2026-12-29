# Can we keep the weight test out of the repeated step?

This is a formula experiment and a mathematical argument for equivalence. There is **no LK certificate for this change yet**. The [checked 512-level proof](COUNTER.md) still uses the original step.

The difficulty with composing counters is easy to miss when the weight is just the letter $R$. Every occurrence may later be replaced by a large formula. We can make the number of copies in the repeated test independent of the number of rounds.

## What happens at a finished interval

Write $P_0(z)$ for `body(z,small)` in [tape.py](../../lk/leanless/orbit/tape.py), and write the [repeated step](../../lk/leanless/orbit/reply.py) as

$$
P_{j+1}(z)=\forall x<L(z)\,(\operatorname{edge}(z,x)\to\neg P_j(x)).
$$

A challenge from $z$ carries $Q,S,T<z$ and $v<B$. It must satisfy `bad(z)` with those values. If $1<Q$, a legal child requires a valid tape. If $Q\le 1$, [the definition of valid](../../lk/leanless/orbit/tape.py) forces $x=0$ and requires the seed

$$
D(S,T,v)=((S<T)\to R(S,v))\land ((S<T)\lor v=0).
$$

Both upper bounds on $x$ admit zero. Also $P_j(0)$ is true at every level, including the base, because there is no challenge with $Q<0$. Thus the small challenge defeats the parent exactly when $D$ is true. This is the one use of $R$ in each move.

## Carry the question to the bottom

Use three disjoint kinds of states. Ordinary states have code $3z$. A finished interval with payload $c=\operatorname{encode}(S,T,v)$ has two states $3c+1$ and $3c+2$, called positive and negative. Use the existing [injective tuple code](../../lk/leanless/orbit/tuplecode.py).

At level zero use $P_0(z)$ on ordinary states, $D$ on positive states and $\neg D$ on negative states. At later levels use the same universal step with negation on each successor, with the following moves.

- A nonsmall challenge leads to $3x$ under the original conditions. The first conjunct of `valid(x)` is vacuous here and can be dropped.
- A small challenge leads to its positive state unconditionally once the challenge passes the arithmetic test `bad`. This move performs no weight test.
- Each finished state has exactly one successor, its opposite with the same payload.

A negation and a sign change cancel. Inductively the two finished states have values $D$ and $\neg D$ at **every** level. The ordinary states agree at the base by construction. If they agree at level $j$, the nonsmall successors give the same answers at level $j+1$. The small successors defeat the parent exactly when $D$ holds, as above. This proves agreement for every fixed number of rounds. The proof uses an external induction over the formula construction. A formal derivation would need to implement the transition lemmas and their repeated use.

All quantifier bounds are terms. On state $w$ the code uses a successor bound

$$
2+w+3(L(w)+\operatorname{encode}(w,w,B)).
$$

For an ordinary state $z\le w$, the old bound $L$ is monotone, and the two payload coordinates $S,T$ are below $z$. The bound also covers the one-step change of sign. The base can quantify over the decoded coordinates up to $w$, since the tuple code dominates its entries. The repeated step uses the previous formula only once.

## What the experiment measures

[terminal.py](terminal.py) constructs both formulas with the actual seed, tuple, tape and move predicates. It checks matching free variables and bounded syntax and counts expanded symbols. Run from the repository root.

~~~bash
(cd lk && python3 -B ../primitive/size/terminal.py)
~~~

| Rounds | Original copies of $R$ | New copies | Original symbols | New symbols | Quantifier rank, old → new |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 512 | 513 | 3 | 1,312,522 | 1,868,400 | 527 → 528 |
| 2,048 | 2,049 | 3 | 5,247,754 | 7,470,192 | 2,063 → 2,064 |

For an atomic weight the extra arithmetic makes the new formula larger. For a common replacement of $s$ symbols per three-symbol weight atom, with no change in adjacent negations, the two 512-round counts become

$$
1{,}312{,}522+513(s-3)
\quad\text{and}\quad
1{,}868{,}400+3(s-3).
$$

The second is smaller starting at $s=1{,}093$. This comparison covers the repeated predicate alone. It leaves out the outer answer test, the rest of the prefix graph, the selection of weights and the derivation of the counter laws. Those may introduce further copies.

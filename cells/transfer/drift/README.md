# A large change on one tick

[Exact goal](statement.goal) · [Audit](../audit_drift.py) · [Generator](../drift.py) · [Endpoint](../endpoint/statement.goal) · [Paper](../../Moving-digit/Moving-digit.pdf)

Here is a different final induction for the moving-digit proof. It starts at the unmasked count at each stage. The mask for a merge is chosen and used within one induction step. No list of masks needs to be stored, and the proof uses the short counters directly.

This is a theorem for a free binary relation encoding local data. It does not interpret those data in terms of the original pigeon-to-hole relation. It does not assume or prove the sampling lemma. Instead its **conclusion** supplies a specific violation of the stability that the sampling lemma would give.

## Statement

Use $X,H,K,q,p,P,S,N,L$ as in the [mask theorem](../mask/README.md). In addition let

$$
 4A\le 3K,\qquad 2wKE\le P,\qquad 16(3J+1)<K .
$$

Write $F(j,b,t,u,a)$ for the bit $R(kP+u,a)$ where $k=(2j+b)(w+1)+t$. The side $b$ is zero for the old stage and one for the following stage. The indices are a tick $t\le w$, a sample word $u<P$ and a mask $a<L$. Write $F_j(u)=F(j,0,0,u,0)$ and $Z_j$ for its count. The theorem supplies the prefix counter laws used to read all these counts.

There are five hypotheses.

1. $F_0(u)$ holds for every sample word.
2. At every stage $j\le J$, $F_j(u)$ implies $F(j,0,0,u,a)$ for each mask.
3. At $j<J$, $F(j,1,0,u,a)$ implies $F_{j+1}(u)$ for each mask.
4. For $j<J$ the two arrays at $t=w$ have the [local witnesses](../mask/README.md#the-local-hypotheses) for each word. Use their actual row addresses $kP+u$ for the two mask orders. The canonical orders and auxiliary labels live at the chosen offset.
5. The final array $F(J,0,w,u,a)$ for $a<q$ has the endpoint witnesses below.

Under these conditions some $a<L$ and $t<w$ witness one of the following changes in the count over $u$.

* On side zero at some $j\le J$ the count drops by more than $E$ from $t$ to $t+1$.
* On side one at some $j<J$ the count increases by more than $E$ from $t$ to $t+1$.

The conclusion includes the two actual prefix readings. The theorem permits arbitrary intermediate arrays. Interpreting adjacent ticks by masks differing in at most one bit is a task for the application.

## Endpoint

[Separate statement](../endpoint/statement.goal) · [Audit](../audit_endpoint.py) · [Proof](../endpoint.py)

For each sample word, each successful final mask receives a fresh digit below $q$. Each used digit $d$ has witnesses $r<K$, $l\le K$ with $r^2\le d$ and $K\le l+r$. The first $l$ positions in turn must have fresh labels below $A$. Both label offsets are below $X$ and are understood as in the [packing lemma](../packing/README.md). For the standalone endpoint use row $2u+0$.

In the intended application the $l$ positions are representatives and the labels are the final quotients. The derivation proves $l\le A$. Therefore the digit passes the threshold for $A$, which accepts at most $15/16$ of all digits since $4A\le3K$. Summing by columns gives a single mask with count $x$ satisfying $16x+P\le16P$.

## How the contradiction works

Suppose no such change occurs. A sweep of $w$ ticks costs at most $wE$. The common mask for one merge gives counts $x,y$ with $Kx\le Ky+2P$. Use the forward sweep to compare $Z_j$ with $x$ and the backward sweep to compare $y$ with $Z_{j+1}$. Thus

$$
 KZ_j\le KZ_{j+1}+2P+2wKE\le KZ_{j+1}+3P.
$$

Bounded induction gives $KP\le KZ_J+3JP$. The endpoint costs one more sweep, so $KP\le Kx+(3J+1)P$ for the final mask. Combining with $16x+P\le16P$ gives $KP\le16(3J+1)P$, a contradiction.

## Checking

From the repository root run

```bash
bash cells/transfer/replay.sh drift
```

Use the case name `endpoint` to check just the last mask. The drift proof includes the endpoint, the common mask, the digit comparison and the representative calculation. The writer emits ordinary strict LK, and the checker compares the result to the externally audited goal. There are no imported theorem instructions.

| Trimmed proof | Strict steps | Set steps | Inductions | Maximum matrix depth | Strict sequent symbols |
| --- | ---: | ---: | ---: | ---: | ---: |
| [Endpoint](../endpoint/padded-strict.txt) | 434,623 | 149,955 | 61 | 147 | 5,400,499,647 |
| [Large change](padded-strict.txt) | 964,001 | 293,691 | 148 | 148 | 18,199,241,924 |

The full generated strict proof before trimming has 2,634,308 steps and occupies 68,700,729 text bytes. Both editions use shared formulas and reuse of premises. The last column expands formulas at each occurrence in a sequent and excludes rule arguments. The trimmed drift proof has maximum formula size 272,305 symbols. Fully writing out a tree also requires dealing with repeated premises. See the [size instructions](../packing/README.md#checking-and-size).

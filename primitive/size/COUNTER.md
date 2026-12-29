# A 512-level counter for the one-shear sample

The one-shear argument calls for a sample of size $q^{96}<H^{192}$. The [earlier auxiliary proof](../counters/README.md) provides a counter up to $H^{256}$ using 2,048 levels. Here we limit the range to $H^{192}$ and get by with **512 levels**. This is a checked auxiliary result. The [full WPHP certificates](../README.md) still follow the earlier argument.

## Why 512 works

Let $r=u+1$, $M=2r^3$ and $h=3M+r(r+1)+2$. The [root proof](../../lk/leanless/scale.py) goes up to the first failing eighth power. At that point it has

$$
r^8\le H < (r+1)^8.
$$

The earlier proof exports the weaker upper bound $H\le r^{16}$. We keep that bound for storage and also export $H\le (r+1)^8$. The remaining inequality has a small polynomial proof.

$$
h-(r+1)^3=5u^3+13u^2+9u+2\ge 0.
$$

Thus

$$
H^{192}\le (r+1)^{1536}=((r+1)^3)^{512}\le h^{512}.
$$

The [capacity calculation](../../lk/leanless/orbit/logspace.py) proves the polynomial identity by addition in the semiring. Nine applications of the interchange identity $(a^2)(b^2)=(ab)^2$ reconcile the two ways of writing the fixed powers. The resulting bound is used with the same prefix construction at depth parameter 9.

## Keeping large terms out of formulas

Two changes address symbol count separately from quantifier depth.

1. For the arithmetic logarithm graph $L$, use $\exists t<x+1\,(t=x\land L(t,k))$ when substituting into the storage proofs. A term substituted for $x$ occurs twice, even if $L$ uses its input many times. The proof derives the logarithm laws for this bounded formula. The statements still refer to the original $L$.
2. [Prove a padding lemma](../../lk/leanless/orbit/named.py) with an existential output. From $X>0$ and $L(X,H)$ obtain a positive $Y$ with logarithm at least $dH$. Squaring $X$ proves the base case $d=2$. Composing the lemma with itself squares $d$. After eight compositions $d=2^{256}$. Intermediate values are numerical variables. This keeps the expanded term for $Y$ out of the counter.

The smaller storage calculation uses $r\ge 2^{32}$. Given $H\le r^{16}$, the weight cap $K\le H^{65536}$ implies $K\le r^{2^{20}}$. Two further squarings cover the products for the logarithmic estimates. These constants concern the counter alone. Other parts of the one-shear draft can retain their larger threshold.

## Exact scope

The three outputs have the [same five prefix laws](../counters/README.md#the-prefix-laws) and a bounded graph. The observable interfaces change as follows.

- **weights.goal** assumes $X>0$, $L(X,H)$, $H\ge 2^{256}$, $K\le H^{65536}$ and a total single-valued weight predicate bounded by $K$. It covers every $N\le H^{192}$.
- **count.goal** has the first three assumptions and an arbitrary section parameter $a$. It counts the indicator of $R(t,a)$ for all such $N$.
- **[padded.goal](padded.goal)** has no assumptions. For every $n$ there exists a $Y$ such that for every $a$ there are $j<n+1$, $H<Y$, $u<H$, $B<Y$ and $b\le B$ with $L(n+1,j)$, $L(Y,H)$, $h\le H$, $1<B$ and the prefix laws for every $N\le(j+1)^{192}$.

In the last statement $\exists Y$ is an **unbounded outer quantifier**. The earlier theorem specifies the term $Y=(2(n+1))^{2^{512}}$. The new theorem leaves the choice of $Y$ open and uniform in $a$. A consumer can choose $Y$ before a bounded induction and use it as a parameter. Moving this unbounded existential into an induction matrix would require a separate argument. The checker still enforces bounded induction on every line.

## Measurements

All rows use the same [symbol convention](README.md). Each pair of pruned proofs has the exact goal of the corresponding unpruned proof. The first and second rows differ in the range and the choice of padding.

| Proof | Inferences | Inductions | Maximum matrix rank | Largest formula in symbols |
| --- | ---: | ---: | ---: | ---: |
| Original padded, strict | 1,902,475 | 142 | 2,080 | $1.290\times10^{166}$ |
| Short padded, strict | 1,301,937 | 142 | 544 | 641,057,205,857,087 |
| Short padded, strict after pruning | 457,194 | 36 | 538 | 581,981,976,335,201 |
| Short padded, set after pruning | 180,960 | 36 | 538 | 581,981,976,335,201 |
| Short frame, strict | 193,793 | 41 | 544 | 18,424,676 |
| Short frame, strict after pruning | 87,854 | 10 | 538 | 18,423,463 |
| Short frame, set after pruning | 35,615 | 10 | 538 | 18,423,463 |

For the pruned set proof of the padded theorem the complete sequent text costs 3,072,846,962,914,871,903 symbols with earlier proof lines reusable. The largest formula has rank 27, while the deepest formula has rank 550. The largest formula still costs much more than the frame on its own. A natural next target is the arithmetic logarithm graph.

## Reproduce

Install the [generator inputs](../README.md#rebuilding-the-proof) in a fresh source checkout. From the repository root, the following command builds both counters, checks their statements, prunes the short proofs, replays both editions and measures the sequents. It requires the generator dependencies and the GMP C++ development library.

~~~bash
bash primitive/size/counter.sh /tmp/counter-study
~~~

The script checks the new goal against the stored statement and the seven reports against [counter-results.txt](counter-results.txt). It also replays the pruned strict padded proof with the [Python checker](../counters/check.py). For just the new unpruned certificates, run this from the repository root with another fresh output directory.

~~~bash
(cd lk && bash leanless/orbit/counters.sh /tmp/short-counts --short)
~~~

Omitting the flag regenerates the original 2,048-level proofs. The [statement audit](../../lk/leanless/orbit/claimcount.py) reconstructs the outer formulas, checks the logarithm against its reference, extracts the bounded graph and checks all its occurrences. The ordinary strict checker verifies the derivations. The set checker verifies the two set conversions.

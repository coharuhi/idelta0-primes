# Two earlier pairs and an arithmetic short key

Work with $Y=2^T$ where $T=dw^3$. The [LK statement](statement.goal) uses the least positive logarithm witness for $Y$. A seed position $(t,v)$ has index $a=dw^2t+v$. The width estimate from the [quadratic design](../design.py) gives $a<T$ on every row.

Write $\gamma_a(u)$ for the stored bit at sample index $u$ in short row $a$. Starting at shift $y<Y$, the input to the generator at stage $i$ has bit

$$
 y_a\mathbin{\mathrm{xor}}\bigl([a<i]\land\gamma_a(u)\bigr).
$$

Evaluate the same quadratic-row generator and the same test $f<L=p^4$ as in the long comparison. Call this $V_i(y)$. The dependence on $f,u$ is suppressed. Let $V_i^+(y)$ toggle the seed bit $i$ first, and let $V_{i+1}^-(y)$ toggle the bit just added. All four expressions are bounded formulas about the original bit and test predicates.

## The two comparisons

At a fixed sample input the pair $V_{i+1}(y),V_{i+1}^-(y)$ is $V_i(y),V_i^+(y)$ in one order. The order depends on $\gamma_i(u)$. This holds even when several generator rows use the same seed position.

If $y,z$ agree at positions above $i$, form $y',z'$ by toggling position $i$. Use the bounded digit construction to produce the two codes. Match $y,y'$ to $z,z'$ in the order that makes bit $i$ equal. Both resulting pairs agree at every position from $i$ onward, so they are available at the previous stage. This matching is chosen **before** the test and sample index. At stage zero agreeing on the whole tail means equality.

## Public description

Use $h=Ly+f<LY$. On one side the two public queries read $V_i(y),V_i^+(y)$. On the other side they read the same tests in reverse order. A public query uses only the stored rows strictly before $i$. The first prediction negates its test result and the second keeps it. For each input their correctness bits dominate the hit on one new test and the miss on the other, in one order. The [audit](../audit_sample_steps.py) reconstructs the generator at each seed position, including both toggle conventions and the placement of the stage guard.

## Replay

Run `bash cells/transfer/replay.sh sample_steps`. The raw strict proof has 205,993 steps. After trimming there are 92,883 [strict](padded-strict.txt) or 39,546 [set](padded-set.txt) steps, with 15 inductions. Maximum depths are 40 overall and 24 in a matrix. The largest matrix has 19,949 symbols. Expanding the conclusion alone gives 2,390,313 symbols.

The [one-use set tree](tree.txt) checks in 69,720 steps. With tree parameters 2 and 36 and identity trimming, counting the strict conversion gives a projection of 11,860,704 steps, 8,544,456,414 sequent tokens and 3,692,145,652 argument tokens. This is roughly 24.5 GB before framing at two bytes per token. The projected literal strict stream has not been replayed.

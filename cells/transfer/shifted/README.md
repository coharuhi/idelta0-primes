# Reindexing long rows without labels

Start with the [local contradiction with public long keys](../indexed/README.md). Replace its two tables of fresh labels for each long comparison by a single number $m<U$ with $U=p^3$. For the two addresses $k,g$ of that comparison the new requirements are

$$
\begin{aligned}
y=x\mathbin{\mathrm{xor}}m &\implies (R(k,x)\to R(g,y)),\\
y=x\mathbin{\mathrm{xor}}m &\implies (R(g+P,x)\to R(k+P,y)).
\end{aligned}
$$

Both range over all $x,y<U$, with $P=p^2$. The [specification](../audit_shifted.py) checks the reindexing arithmetic, the directions and the shared mask. The [divisor argument](../dyadic.py) proves the dyadic condition for $U$ from the existing hypothesis that $U$ is the least positive number with logarithm $w$. The unit case uses the logarithm of one. In the doubling step, an odd divisor of $2r$ must have an even cofactor, so it already divides $r$.

The [interval comparison](../xor_shift/README.md) applies twice. Hence the excess in the original order is at most the excess on the direct test rows. The [public key](../ledger/README.md) can then be used on each slice as before.

This remains a conditional result. The direct rows at $g,g+P$, the displayed implications and the interpretation of the operational and public tables are still inputs. The change concerns the long comparisons only. Other label arguments, including those in the merge, are unchanged.

## Replay

Run `bash cells/transfer/replay.sh shifted`. The raw proof contains 6,210,860 strict steps and 1,246 bounded inductions.

| Checked edition | Steps | Inductions | Sequent symbols with reuse |
| --- | ---: | ---: | ---: |
| [Strict](padded-strict.txt) | 2,118,403 | 289 | 148,412,731,940 |
| [Set](padded-set.txt) | 613,263 | 289 | 45,048,799,397 |

The largest matrix has 5,071,727 symbols. Maximum quantifier depths are 221 overall and 217 for an induction matrix. These measurements allow reuse of inferences. There is no full literal tree check here.

# From relativized WPHP to unbounded primes

The [two arithmetic conclusions](STATEMENTS.md) follow by applying WPHP to a bounded arithmetic relation. To check the closed proof, run `python3 verify.py primes` after [restoration](README.md#quick-start).

## Reduction

Write $[r]=\{z:0\le z<r\}$. For $a\ge6$, put $x=a^{10}$ and $e=\lfloor\log_2 a\rfloor$. Assume there is no prime in $(a,a^{11}]$. Every prime divisor of any row $x+i$, $i<a$, is then at most $a$. Each row has at least $9e$ bit positions. The proof constructs a bounded relation from $[9ae]$ to $[8ae]$ that is total and has no collision.

Euclid's lemma follows from bounded minimization. Suppose $p\mid xy$ and $p\nmid y$. Let $u$ be the least positive multiplier with $p\mid uy$, using $p$ itself as an upper bound. Division by $u$ shows that the remainder of any other such multiplier again gives a multiple of $p$ when multiplied by $y$. Minimality makes this remainder zero. Thus $u\mid p$ and $u\mid x$. Since $u\ne 1$, we have $u=p$.

The proof avoids a code for a complete factorization. It represents a power of $p$ by a positive integer all of whose prime divisors equal $p$, allowing one. For each prime $p$ and positive $y$, choose the largest divisor $M$ of $y$ whose prime factors are all smaller than $p$. For each power $v$ of $p$ with $pv\mid y$, the step from $Mv$ to $Mvp$ supplies a logarithmic interval. Write $L(t)=\lfloor\log_2 t\rfloor$. Every $j<L(y)$ has a representation

$$
 j=L(Mv)+h,\qquad 0\le h\le L(p).
$$

To find one, take the least prime cutoff for which a supported divisor has log greater than $j$, then the least power causing that crossing. Conversely, for a given row, the number $2L(Mv)+h$ determines the step and the offset. Indeed it is strictly below $2L(Mvp)$, and successive steps are ordered. Doubling the width pays for the possible rounding unit.

For each prime $p\le a$, select the first row with maximal $p$-power divisor. If $i$ is the selected row for the chosen step, encode its prime and $j$, using code zero for two and $(p-1)/2$ otherwise. This block has size $(\lfloor a/2\rfloor+1)9e$.

Otherwise let $t$ be that selected row, $u=pv$ and $T=u(\lfloor a/u\rfloor+1)$. Both $x+i$ and $x+t$ are divisible by $u$. Use $d=i-t$ when $i>t$, and $d=T+i-t$ when $i<t$. Then $u\mid d$ and $1\le d\le a$. For the second case, $t-i\ge u$ gives the upper bound. Transport the same step to $d$, replacing $M$ by the corresponding prior divisor $N$ of $d$. Encode $d-1$ and $2L(Nv)+h$ in the second block, of size $2ae$. Decoding recovers $p,v,h$, hence $t$ and then $i$ because $T>a$. The original prior divisor is unique, so $j$ is recovered too.

Finally

$$
   (\lfloor a/2\rfloor+1)9e+2ae\le8ae
$$

for $a\ge6$. Three applications of the product argument to doubling give the needed $9:8$ result, including equality. Its full derivation is specialized to the arithmetic relation. Taking $a=n+6$ gives unboundedness.

## Rebuilding the application

Run these commands from `lk/` after restoration.

```sh
python3 verify.py primitive
python3 rebuild.py
python3 rebuild.py --full
```

The first command checks the reduction, including a 616,284-inference derivation of the implication from the exact arithmetic WPHP instance to the two prime statements. The reduction uses no summation rules. Checking the implication alone leaves its premise to be proved. The complete prime certificate also proves that premise.

The small rebuild regenerates the reduction. A full rebuild also specializes the existing relativized proof, joins the proofs, and checks the resulting files by SHA-256. It takes the doubling certificate as an input. Use `python3 rebuild.py --doubling certs/wphp.lk` to supply the restored file directly. With `--full`, the script first recovers that same file from the lossless difference data. Allow about 2 GiB of temporary disk space, more if retaining the outputs.

The C++ verifier checks the singleton sequents for the conjunction and both projections. Their proof references after the final `keep` are 616350 for the conjunction, 616353 for the bound and 616356 for unboundedness. The final `end` selects unboundedness. The checker rejects every declaration of the extra predicate in this certificate.

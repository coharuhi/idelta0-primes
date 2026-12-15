# Unbounded primes in $I\Delta_0$

**15 December 2026 · Direct sequent derivation**

[Restore and verify the proof](#verification) from a checkout of this repository.

The last instruction of `certs/unbounded.lk` selects the singleton sequent

$$
 \forall n\;\exists p\;(n<p\land \operatorname{Prime}(p)).
$$

A second closed sequent gives the quantitative bound

$$
 \forall a\;\bigl(6\le a\to
    \exists p\le a^{11}\;(a<p\land \operatorname{Prime}(p))\bigr).
$$

Here the prime condition is literally

$$
 1<p\ \land\ \forall d<p+1\;
 \bigl((\exists t<p+1\;p=d\cdot t)\to(d=1\lor d=p)\bigr).
$$

The power is a fixed product of eleven factors. The proof uses the language of arithmetic, with no free predicate, total exponentiation, completeness principle or WPHP axiom. Both sentences have no assumptions. The checker reads the two separately proved projections at references 616353 and 616356 after the last `keep` instruction. Their conjunction has reference 616350.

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

## Verification

From the repository root, use Python 3.11 or later with the standard `lzma` module and g++ with C++17 support. Allow about 1 GiB of disk space for the restored files and several GiB of RAM for each large replay. Run them sequentially.

```sh
cd lk
python3 restore.py
sha256sum -c SHA256SUMS
python3 verify.py
python3 verify.py python
```

The [restoration script](restore.py) joins the numbered parts in `packed/`, decompresses the xz streams and uses [columns.cpp](columns.cpp) to turn columns of reference differences back into plain text. It checks SHA-256 before installing each file. An existing file with a different hash stops restoration. The proof checkers read the restored text directly.

The first replay checks five LK templates, derives two summation rules from the compact definition record, and then checks the full proof with the C++ verifier. It reconstructs both target formulas, checks their conjunction and each projection, and rejects any oracle declaration. The Python replay independently checks the final statement using the surface rules.

```sh
python3 verify.py primitive
python3 verify.py negative
python3 rebuild.py
python3 rebuild.py --full
```

The primitive check includes the 616,284-inference arithmetic reduction from the exact specialized WPHP sentence to both prime statements. This reduction has no summation rules. The full proof discharges that WPHP premise. Negative tests deliberately change targets or a rule side condition. The small rebuild writes the reduction in a fresh directory. The full rebuild also regenerates the WPHP instance and joins the proofs. Allow about 2 GiB of temporary disk space for a default full rebuild, more when retaining all outputs.

The generator uses the earlier closed doubling proof as an input. Supply it with `python3 rebuild.py --doubling /path/to/doubling_full.lk` or use the bundled lossless difference file. The latter restores the original doubling proof from the shared portion of the two files and verifies its SHA-256 before use. The proof checker needs neither the previous archive nor this reconstruction.

## Scope of verification

| Item | Count |
|---|---:|
| Proof bytes | 843,552,623 |
| Shared proof inferences | 26,209,275 |
| Explicit bounded induction instances | 2,733 |
| Syntax declarations | 9,541,405 |
| Short and wide summation uses | 3,087 and 32 |
| Oracle declarations in the final stream | 0 |

The proof format is one-sided LK with arithmetic axioms, bounded induction and two derived rules for bounded summation. The admissibility argument uses finite definitions and bounded predicate substitution. The compressed proof has not been physically expanded into a primitive-only LK file. The checkers and expansion procedure have not been formally verified in PRA.

Full proof SHA-256

`a20f253b8230c24468a6a4a5fe2fe2f85a09fec747948f3c34b0b43ef2018e5b`

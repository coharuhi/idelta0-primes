# Lagrange’s four-square theorem in $I\Delta_0$

[Main.lean](Main.lean) proves both the usual sentence and a version with explicit bounds.

```lean
theorem four_squares_idelta0 :
    𝗜𝚫₀ ⊢ “∀ n, ∃ a, ∃ b, ∃ c, ∃ d, n = a*a + b*b + c*c + d*d”

theorem four_squares_bounded_idelta0 :
    𝗜𝚫₀ ⊢ “∀ n, ∃ a < n+1, ∃ b < n+1, ∃ c < n+1, ∃ d < n+1,
      n = a*a + b*b + c*c + d*d”
```

Berarducci and Intrigila proved four squares over bounded induction extended by a weak pigeonhole principle in [*Combinatorial principles in elementary number theory*](https://doi.org/10.1016/0168-0072(91)90096-5) (1991). Here the [quantitative weak pigeonhole theorem](../WeakPigeonhole.lean) is proved within the project. Its only application in this folder is to a particular map from $6p$ inputs to $5p$ slots.

Work in an arbitrary model of bounded induction. Write $R(n)$ for the bounded formula saying that $n$ is a sum of four squares with each witness at most $n$. This bound is automatic since $u\le u^2$ for every natural number $u$.

## 1. Two squares modulo an odd prime

Let $p$ be an odd prime. Suppose for a contradiction that

$$
x^2+y^2+1\equiv 0\pmod p
$$

has no solution. In particular $-1$ is a nonsquare, and for every $x$ the residue $t=x^2+1$ is nonzero and cannot be the negative of a square.

Use representatives $0\le x < p$. Put $h(x)=0$ when $2x < p$ and $h(x)=1$ when $2x > p$. Within either half, $x^2$ determines $x$, since equal squares modulo a prime have equal or opposite roots.

Arrange the inputs in six rows of length $p$ and the outputs in five rows of length $p$, numbered from zero. All column arithmetic is modulo $p$.

**The first four input rows.** Preserve the row and send $x$ to column $x^2$ on the lower half and $-x^2$ on the upper half. This is injective within each half. A collision across halves would give $u^2=-v^2$ with $v\ne 0$, making $-1$ a square. We make no assumption that these four rows are filled.

**The two remaining input rows.** Write their indices as $4+i$ with $i=0,1$. For column $x$, inspect $t=x^2+1$.

* If $t$ is a square, take the root $y$ with $h(y)=i$. Both halves have a root since $t\ne 0$. Use output row $4$ and column $z=x+y$. The equation $y^2=x^2+1$ gives $z^2=2xz+1$. Thus $z\ne 0$, and cancellation of $2z$ determines $x$ uniquely. Now $y$ and $i$ are determined too.
* If $t$ is a nonsquare, use row $2i+h(x)$ and column $t$. This column is unused by the first four input rows because it is neither a square nor the negative of a square. The row determines $i$ and $h(x)$, and $t$ determines $x^2$, hence $x$.

The routing relation is bounded, every input has an output, and two distinct inputs cannot share an output. [Bounded minimization](../RelationalPigeonhole.lean) selects an injection. The quantitative weak pigeonhole bound with parameter $6$ would give

$$
6\cdot 6p \le 7\cdot 5p,
$$

which is impossible. This proves the modular equation has a solution.

The Lean argument runs through [Residues](Residues.lean), [Signs](Signs.lean), [Slots](Slots.lean) and [Modular](Modular.lean). The last file proves both the bounded definability of the graph and the theorem `minus_one`.

## 2. A represented multiple of the prime

Replace the two solution coordinates by their distances $r,s$ to the nearest multiples of $p$. Their squares are unchanged modulo $p$, and $2r,2s\le p$. Consequently

$$
0 < r^2+s^2+1 = mp < p^2.
$$

The tuple $(r,s,1,0)$ witnesses $R(mp)$ with $0 < m < p$. By bounded minimization choose the least positive $m$ with $R(mp)$. We show $m=1$.

## 3. Descent without signed arithmetic

For $A=(a,b,c,d)$ write $N(A)=a^2+b^2+c^2+d^2$. Choose $A$ with $N(A)=mp$ and suppose $1 < m < p$. Round each coordinate of $A/m$ to the nearest integer, rounding ties down, to obtain $X=(x,y,z,w)$. Let $S$ be the sum of the four squared distances between corresponding coordinates of $A$ and $mX$. Each distance is at most $m/2$, so $S\le m^2$.

Both endpoints are impossible.

* If $S=0$, each coordinate of $A$ is divisible by $m$, so $m^2$ divides $mp$.
* If $S=m^2$, all four distances equal $m/2$. Each coordinate has the form $mk+r$ with $2r=m$. Its square is $m^2(k^2+k)+r^2$. The four copies of $r^2$ sum to $m^2$, so again $m^2$ divides $mp$.

Either case would give $m\mid p$. Hence $0 < S < m^2$.

The useful form of Euler’s identity shifts just the first coordinate. Put $D=A\cdot X$. For any $t$, the sum $n$ of the squares of

$$
|D-t|,\quad |ay+cw-bx-dz|,\quad |az+dy-cx-bw|,\quad |aw+bz-dx-cy|
$$

satisfies $n+2tD=N(A)N(X)+t^2$ by expansion. Lean expresses $|u-v|$ as $(u-v)+(v-u)$ using truncated subtraction. Taking $t=p$ gives the first identity below. Expanding the squared distances gives the second.

$$
n+2pD=mpN(X)+p^2,\qquad
S+2mD=mp+m^2N(X).
$$

Multiply the first by $m$ and the second by $p$ and cancel to get $mn=pS$. Since $p$ is prime and $0 < m < p$, we have $n=kp$ and $mk=S$. Thus $0 < k < m$, yet $R(kp)$ holds by construction. This contradicts minimality.

See [Norm](Norm.lean) for the shifted identity, [Rounding](Rounding.lean) for the endpoint cases and [Descent](Descent.lean) for the smaller multiplier.

## 4. All natural numbers

The prime $2$ is $1^2+1^2+0^2+0^2$, so every prime is represented. Taking $t=0$ in the same identity proves that representations multiply. If there were a least failure of $R$, it would exceed $1$ and have a prime divisor. Both the divisor and the smaller quotient are represented, a contradiction. This uses the bounded predicate $\neg R$ and requires no list of prime factors.

[Main.lean](Main.lean) finishes the proof in every model. Foundation’s completeness theorem and the [equivalence of the two presentations of bounded induction](../../STATEMENTS.md) give the two first-order provability statements above.

## Verification

Run the following from the [Lean project directory](../../) with the pinned dependencies available. Lake reuses compiled modules.

```bash
lake build BoundedPrimes.FourSquares.Main --wfail
bash scripts/verify.sh --replay
```

The [combined verification](../../verification.txt) covers both four-square statements, including a check that each proof uses relativized WPHP via arithmetic specialization. Run `bash scripts/check-certificate.sh` for the combined export. For a separate check of just the two conclusions and their dependencies, run the following with Nanoda 0.4.17 available as `nanoda_bin`.

```bash
work=$(mktemp -d)
cp BoundedPrimes/FourSquares/nanoda.json "$work/"
lake env leanexport BoundedPrimes.FourSquares.Main -- \
  FFL.FirstOrder.Arithmetic.BoundedPrimes.four_squares_idelta0 \
  FFL.FirstOrder.Arithmetic.BoundedPrimes.four_squares_bounded_idelta0 \
  > "$work/four-squares.ndjson"
(cd "$work" && nanoda_bin nanoda.json)
```

Both conclusions depend only on `propext`, `Classical.choice` and `Quot.sound` in the Lean metatheory. The [checker configuration](nanoda.json) rejects other axioms. The export can be regenerated locally with the commands above.

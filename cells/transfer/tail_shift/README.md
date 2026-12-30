# An XOR image in a final interval

Let $n$ satisfy the dyadic divisor criterion and the short count bound, and let $c\le n$. For a row $s$ suppose that for $x,y<n$,
$$
  y=x\mathbin{\mathrm{xor}}m\ \land\ R(s,x)\quad\Longrightarrow\quad c\le y.
$$
The [checked statement](statement.goal) gives the five laws of the source counter and proves that its reading $u$ at $n$ satisfies $u+c\le n$.

The target count at $t$ is zero for $t<c$ and otherwise the unique $v$ with $c+v=t$. This graph uses the bound $v<t+1$. The proof constructs a reading by taking the difference, checks the zero and successor equations, then applies the [dyadic interval comparison](../xor_shift/README.md) to this graph. The threshold is inclusive, including at the boundary $t=c$. No relation coding the target interval is needed.

Run `bash cells/transfer/replay.sh tail_shift` for the [statement audit](../audit_tail_shift.py) and the raw proof of 441,887 strict steps. Trimming gives 220,952 [strict](padded-strict.txt) or 88,237 [set](padded-set.txt) steps with 28 bounded inductions. The [one-use set tree](tree.txt) checks 140,709 steps. No full literal strict replay is claimed for this result.

See [the endpoint](../terminal/README.md) for the application.

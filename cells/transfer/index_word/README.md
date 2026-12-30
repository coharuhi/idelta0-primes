# A unique block from the higher digits

[Statement](statement.goal) · [Generator](../index_word.py) · [Statement audit](../audit_index_word.py)

Let $J=j+m$, $t=2^{jr}$ and $U=2^{mr}$ with $Q=tU$. The digits above position $j$ of a word determine a unique $b<Q$ with $bt<Q$. To construct it, prescribe the $mr$ bits of a word below $U$. Division of each position by $r$ identifies both the source digit and its bit. To prove uniqueness, use $bt<Q$ to bound any candidate by $U$ and compare its bits. The proof includes $m=0$.

Run `bash cells/transfer/replay.sh index_word` for the statement audit and the raw proof with 190,042 inferences and 31 bounded inductions.

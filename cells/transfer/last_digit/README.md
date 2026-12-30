# Reading the last digit

Only the current digit matters at the last stage. The first $r$ bits of a window in the [first order](../layout/README.md) are already in numerical order. Set $q=2^r$ and let $N\ge q$ be the full mask range. The [statement](statement.goal) needs $jD+r\le H$ for the current digit to fit. There is no assumption on bits outside it.

For each word $x$ choose $m<q$ encoding its current digit. For **every** $a,d<q$ with $d=a\mathbin{\mathrm{xor}}m$, every word placed by mask $a$ on $x$ has digit $d$. Although the test searches for bit positions below $N$ and the digit below $q$, both find the same least power at a given index. Thus the whole-window test used for the sample can also be used for the last $q$ trials.

Run `bash cells/transfer/last_digit/literal.sh` for the [fully expanded strict proof](strict.txt) of 817,482 inferences and 14 inductions. It has 328,541,077 sequent tokens and 143,647,703 argument tokens. Its [one-use set input](tree.txt) has 46,143 steps. Run `bash cells/transfer/replay.sh last_digit` to regenerate the original 189,359 steps and [audit the goal](../audit_last_digit.py). The trimmed sizes are 76,911 [strict](padded-strict.txt) and 27,805 [set](padded-set.txt) steps.

See [the endpoint](../terminal/README.md) for the application.

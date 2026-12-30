# Reading the tested digit in both orders

[Statement](statement.goal) · [Generator](../mask_digit.py) · [Statement audit](../audit_mask_digit.py)

For numerical index $gq+d$ the tested digit is read from the lowest $r$ bits, where $q=2^r$. In the first layout these are the bits at physical positions $jD+i$. In the second layout they are at $(j+1)D+i$, for $i<r$. The proof uses the corresponding piece of the position map, then the fact that $gq$ is an even multiple of each binary place below $q$. Consequently those bits agree with the low bits of $d$.

The proof also constructs a word with any prescribed first mask, keeping every bit outside that window. This supplies a word for each child even if the test fails at every digit.

Run `bash cells/transfer/replay.sh mask_digit` for the statement audit and the raw proof with 199,386 inferences and 32 bounded inductions.

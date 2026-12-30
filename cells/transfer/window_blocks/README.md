# Parent and child indices in ordered windows

[Statement](statement.goal) · [Generator](../window_blocks.py) · [Statement audit](../audit_window_blocks.py)

In the second order the parent digits lie outside the window. In the first order its second numerical digit $c$ is read at the beginning of the next physical digit. Thus, given the parent block $b$, the newly specified child is $bq+c$. This uses the [shift of higher bits](../place_shift/README.md).

Run `bash cells/transfer/replay.sh window_blocks` for the statement audit and the raw proof with 217,895 inferences and 34 bounded inductions.

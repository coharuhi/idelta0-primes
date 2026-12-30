# Two copies of a multiplier row

[Statement](statement.goal) · [Generator](../multiplier.py) · [Audit](../audit_multiplier.py)

For distinct field values $a,b$, label $u$ by the bitwise agreement vector of $au$ and $bu$ in the first copy and its complement in the second. The labels determine $u$ within either copy by distributivity and cancellation. When the low bits agree, the label in the first copy has a set low bit and the label in the second has a clear low bit. For $a=b$ use $u$ in the first copy and leave the second unlabelled.

Run `bash cells/transfer/replay.sh multiplier` for 187,180 inferences and 29 bounded inductions.

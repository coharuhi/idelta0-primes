# The reading of a hole

[Statement](statement.goal) · [Generator](../shear.py) · [Statement audit](../audit_shear.py)

Write a hole as $h=t(qz+e)+v$, with $v<t$ and $e<q$. For field point $x$ and multiplier $u$, evaluate the color polynomial of $z$ at $x$. The reading is $e$ exclusive or the low bits of the product of that evaluation and $u$. Its row number is $(xp+u)q+d$, where $d$ is the reading.

The proof derives existence and uniqueness from division, the least marked color, and the [projected product](../products/README.md). It requires totality of the color and product tables. Cancellation is only used later.

Run `bash cells/transfer/replay.sh shear` for the statement audit and the raw proof with 438,529 inferences and 67 bounded inductions.

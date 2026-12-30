# The projected reading in the combined proof

[Statement](statement.goal) · [Generator](../projected_merge.py) · [Construction](../projected_rows.py) · [Statement audit](../audit_projected_merge.py)

This extends the [numbered merge](../numbered_merge/README.md). The proof now computes a [reading](../shear/README.md) from the high quotient and current digit of the hole. It constructs the counter of [fresh labels](../product_labels/README.md) for each pair of representatives. The hypothesis on agreement of two entries outside a polynomial root set is discharged, as is the existence of a unique reading for each hole and field pair.

The field-size parameters satisfy $q=2^r$, $B=2^k$, $p=qB$ and $N=Bp$ for the label bound $N$. The product table must be total and satisfy [cancellation for product differences](../products/README.md). The color table must be total and satisfy polynomial separation. These field properties are assumptions. The two remaining conditions on the placed words concern earlier survivors and survival of the new reading. The prior parameter, sampling and reader assumptions still apply.

Run `bash cells/transfer/replay.sh projected_merge` for the statement audit and the raw proof with 9,002,275 inferences and 1,779 bounded inductions. The collision conclusion is compared with the matrix of the original WPHP goal.

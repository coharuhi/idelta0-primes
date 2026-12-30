# The local merge in the combined collision proof

[Statement](statement.goal) · [Generator](../scheduled_merge.py) · [Construction](../scheduled_rows.py) · [Statement audit](../audit_scheduled_merge.py)

This is the conditional proof of the free-relation WPHP matrix with the local merge hypothesis removed. It extends [projected readings](../projected_merge/README.md). Every occurrence of the survivor predicate, including those inside the counters and the terminal test, now checks the [earlier readings of the word](../schedule/README.md).

1. The proof constructs a word from each seed by bounded bit coding. This supplies the center of the window.
2. The [window lemmas](../changes/README.md) show that the first order preserves all earlier readings and the second adds the new one. The pitch follows from the window and digit widths.
3. At each width, two survivors in the same interval coincide. This gives both the terminal uniqueness bound and the separation needed in the [exceptional-point argument](../fibers/README.md).
4. With the [numbered representatives](../numbered_merge/README.md) and [fresh multiplier labels](../product_labels/README.md), these facts supply the merge for every stage and sample.

The proof still assumes numerical bounds, field and polynomial laws, and conditions on the seed, test and reader tables. The auxiliary rows of the binary predicate begin at $2n$. To conclude WPHP for an arbitrary input the auxiliary interpretation and remaining conditions have to be constructed. The audit reconstructs the hypotheses, including the two descriptions of the mask tests, and checks the concluding matrix against [wphp.goal](../../../lk/certs/wphp.goal).

Run `bash cells/transfer/replay.sh scheduled_merge`. The untrimmed shared proof has 9,373,438 raw inferences and 1,814 bounded inductions.

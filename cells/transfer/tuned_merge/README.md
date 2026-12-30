# The collision proof with constructed parameters

[Statement](statement.goal) · [Generator](../tuned_merge.py) · [Audit](../audit_tuned_merge.py)

The proof combines the [scheduled merge](../scheduled_merge/README.md) and [simultaneous numerical choice](../tuning/README.md). For each $n$ it produces witnesses including the ambient bound and both reader sizes. All 51 size conditions occur as **conjuncts** of the conclusion. The [audit](../audit_tuned_merge.py) checks this quantifier order and the full substitution into the independently checked scheduled theorem.

**The collision statement remains conditional.** The residual implication requires properties of the field and polynomial tables, the public tests, the short and long seed comparisons and the two readers. Their bounded interpretations in the original relation still have to be supplied. The matrix of [the original goal](../../../lk/certs/wphp.goal) is unchanged.

Run `bash cells/transfer/replay.sh tuned_merge` for 9,874,151 raw inferences and 1,854 bounded inductions.

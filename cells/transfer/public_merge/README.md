# A direct public test in both sample comparisons

[Statement](statement.goal) · [Generator](../public_merge.py) · [Audit](../audit_public_merge.py)

The [test numbers](../test_keys/README.md) identify the order, stage, prefix and mask. Every public test now decodes that number and evaluates the masked cell test on the supplied word. This substitution applies to public predictions, short tests, long tests and their comparisons. Both hypotheses specifying the meaning of the old public test table have been discharged.

This extends the [proof with constructed parameters](../tuned_merge/README.md). It retains assumptions on the rows recording the sampled outcomes, the short and long comparison tables, the field and the readers. The [construction](../public_rows.py) and statement audit agree on the formula at every use.

Run `bash cells/transfer/replay.sh public_merge` for 9,904,567 raw inferences and 1,854 bounded inductions.

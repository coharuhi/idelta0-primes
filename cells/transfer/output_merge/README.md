# Two readers with explicit output bits

[Statement](statement.goal) · [Generator](../output_merge.py) · [Bit projections](../reader_output.py) · [Audit](../audit_output_merge.py)

This extends the [comparison proof](../comparison_merge/README.md). Two relations formerly described how a candidate specifies an output. The proof now reads the candidate bits directly, including inside the formulas that define the first missed edit.

* A slot is addressed by a power of two $h=2^t$. In the short reader a candidate supplies a word of $b$ bits starting at bit $bt$. Two words agreeing with this candidate agree at every position.
* The long word has $8H$ bits, arranged in eight groups of $H$. Column $j<H$ supplies position $Hi+j$ from bit $8t+i$ of its candidate. If two words differ, division of a differing position by $H$ identifies a column where no single candidate can describe both.

The output tests use a bounded search for $t$ and are defined even on malformed inputs. The separation arguments require no assumption that a candidate exists. The proof chooses the column count $H$, establishes the two exact binary lengths and proves the positivity of the column count. The audit checks all 56 numerical facts as conjuncts, removes both separation premises and reconstructs the new tests throughout the remaining statement.

**This is conditional.** Proving that the intended candidates supply the requested and earlier outputs is a separate task. The proof still needs the field, polynomial, scoring and edit data described by the remaining hypotheses. The audited conclusion is the [original free-relation matrix](../../../lk/certs/wphp.goal).

Run `bash cells/transfer/replay.sh output_merge`. The untrimmed shared proof has 10,261,613 raw inferences and 1,856 bounded inductions.

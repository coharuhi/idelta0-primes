# A single survivor per quotient

[Statement](statement.goal) · [Independent formula reconstruction](../audit_survivors.py) · [Generator](../survivors.py)

Let $Q$ be a positive power of two. Fix a word $w$. At each dyadic width $t<Q$ and interval $[2tc,2t(c+1))$, the bit $R(b+wQ+t,c)$ selects one of the two halves. Only a hole in the selected half can survive. The bit may depend on the higher part $c$. No assumption about the table is needed.

Two survivors in the same interval of width $Q$ coincide. Take the least dyadic width $s\le Q$ at which they share an interval. If $s>1$, its half is again dyadic. The two holes face the same choice at that half-width, so they share a smaller interval. Thus $s=1$. The argument uses one bounded minimum, with no sequence of quotients. The [divisor criterion](../audit_xor_shift.py) expresses the dyadic condition inside arithmetic.

A digit determined by a prescription and the higher digits can be read one bit at a time this way. For the merge, the actual table must still be defined and related to the field readings.

Run `bash cells/transfer/replay.sh survivors` or `bash cells/transfer/survivors/literal.sh`. The latter [checks](strict.txt) 6,478 fully expanded strict inferences, including one bounded induction.

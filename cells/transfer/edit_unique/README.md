# The reader selects only one edit

[Statement](statement.goal) · [Proof](../edit_unique.py) · [Audit](../audit_edit_unique.py)

A missing edit asks for a new word at a dyadic slot while keeping every earlier defined dyadic slot of the old state. First minimize the state, then the slot, then the requested word. Two triples passing these tests have equal states, since either strict inequality would contradict the other triple's first minimality condition. With the states identified the same argument applies to the slots and then the words.

Run `bash cells/transfer/replay.sh edit_unique` for 2,338 raw shared inferences. The example uses a free relation with the reader's uniqueness guard. The derivation is also generated directly for the two concrete readers.

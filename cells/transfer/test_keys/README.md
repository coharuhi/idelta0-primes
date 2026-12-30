# Arithmetic addresses for the mask tests

[Statement](statement.goal) · [Generator](../test_keys.py) · [Audit](../audit_test_keys.py)

A test has a stage $j$, an order bit $b$, a prefix length $t\le w$ and a mask $a<L$. Its address is $L((2j+b)(w+1)+t)+a$. Three applications of division with remainder recover all four coordinates. The two orders have disjoint addresses.

Run `bash cells/transfer/replay.sh test_keys` for 8,005 raw inferences and one bounded induction.

"""Fail unless every principal theorem depends only on Lean's standard axioms."""
import re
import sys

ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
REQUIRED = {
    "unbounded_primes_idelta0",
    "primes_expanded",
    "prime_bound_idelta0",
    "pigeon_idelta0",
    "double_pigeonhole_idelta0",
    "primes_target",
    "four_squares_bounded_idelta0",
    "four_squares_idelta0",
    "message_idelta0",
    "poly_sum_idelta0",
    "first_design_idelta0",
    "update_provable",
    "message_provable",
    "iteration_provable",
    "comprehension_provable",
    "poly_provable",
    "short_pigeonhole_provable",
    "iff_defined",
    "oracle_bound",
    "oracle_collision",
    "doubling_provable",
    "quantitative_provable",
    "recovered_pigeon_idelta0",
    "recovered_double_pigeonhole_idelta0",
    "recovered_weak_pigeonhole",
}

text = open(sys.argv[1], encoding="utf-8").read()

if re.search(r"(?m)^.*\berror\b", text):
    sys.exit("Lean reported an error while checking the main theorems.")

seen = {}
for name, axioms in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", text, re.S):
    seen[name.split(".")[-1]] = {a.strip() for a in axioms.split(",") if a.strip()}
for name in re.findall(r"'([^']+)' does not depend on any axioms", text):
    seen[name.split(".")[-1]] = set()

missing = REQUIRED - seen.keys()
if missing:
    sys.exit(f"No axiom report for: {sorted(missing)}")

bad = {n: sorted(a - ALLOWED) for n, a in seen.items() if n in REQUIRED and a - ALLOWED}
if bad:
    sys.exit(f"Non-standard axioms used: {bad}")

for n in sorted(REQUIRED):
    print(f"OK  {n}: {sorted(seen[n])}")
print("All principal theorems use only propext, Classical.choice and Quot.sound.")

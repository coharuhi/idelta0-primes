"""Arithmetic-only primitive proof from the specific 9-to-8 principle."""
import sys
import write as W, inst, emit_lk
from concrete import permutation,logarithm
from functools import cache

def run(out):
    W.run(out)
    W.subst_lemma=cache(W.subst_lemma)
    # Any unused predicate letters in earlier arithmetic proofs are sent to equality.
    total=inst.copy('log_total_full',W.EQ,permutation())
    rules=inst.copy('log_rules_full',W.EQ,permutation())
    print('log proofs',W.total_lines,flush=True)
    arg=inst.copy('argument',logarithm())
    result=W.apply(arg,total,rules)
    emit_lk.finish(out,result)
if __name__=='__main__':
    sys.setrecursionlimit(50000)
    run(sys.argv[1])

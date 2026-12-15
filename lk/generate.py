"""Build the primitive prime proof or an early checkpoint."""
import sys
import common, polynomial, write as W, emit_lk
from functools import cache
def run():
    sys.setrecursionlimit(50000)
    path=sys.argv[1]
    stage=sys.argv[2] if len(sys.argv)>2 else 'full'
    common.setup(path)
    polynomial.init()
    W.subst_lemma=cache(W.subst_lemma)
    import divisors
    result=divisors.setup_divisors()
    if stage!="div":
        import powers
        result=powers.setup_powers()
    if stage not in ("div","powers"):
        import lengths
        result=lengths.setup_lengths()
    if stage not in ("div","powers","logs"):
        import cuts
        result=cuts.setup_cuts()
    if stage not in ("div","powers","logs","cuts"):
        import slots
        result=slots.setup_slots()
    if stage not in ("div","powers","logs","cuts","slots"):
        import rows
        result=rows.setup_rows()
    if stage=="full":
        import routing
        result=routing.setup_routes()
        import primes
        result=primes.final()
    emit_lk.finish(path,result)
if __name__=='__main__':run()

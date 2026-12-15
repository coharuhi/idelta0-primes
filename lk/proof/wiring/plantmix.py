"""Use the same chosen trees for the first discrepancy estimate and the join."""
from chosen import *


def selected_clauses():
    # Read the row and its suffix from the single existential witness. Only
    # their formulas are needed here. joined.py discharges the assumptions.
    _, selected = open0(at(load_goal('chosen'), *constants()), 25)
    record = W.sub(cut_bex(selected.f), V(2398), F.code)
    forall = split(hyp(record), 9)[-1]
    row = hyp(LT(F.current, rows(F.J)))
    entry = at(inst(forall, F.current, row), F.y, *F.context, F.y0, F.y1)
    _, statement = open0(entry, 2)
    *clauses, leaf, step, roots = split(statement, 13)
    return clauses


def run():
    inst0 = expand.copy('flipped', fill(selected_clauses()))
    return gens([*F.params, F.code, F.y0, F.y1], at(inst0, *F.outer))


if __name__ == '__main__':
    setup0(sys.argv[1])
    W.finish(run())

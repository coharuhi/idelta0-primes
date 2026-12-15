"""Close all the arithmetic dependencies. The final statement contains only the three probe laws."""
from observe import *
from raised import grow_le
from large_normal import setup_normal
modules = [*algebra_modules, 'divisorblock', 'gaincount', 'degreebudget', 'divisorcount', 'rowgap',
    'rowshift', 'rowcover', 'exceptionmass', 'divisorcover', 'residue', 'residue_separation', 'observe']


def assemble(names):
    facts = [previous(k) for k in base_names]
    for k in names:
        p = previous(k)
        for earlier in facts:
            if p.f < 0 or W.expr[p.f][0] != '|':
                break
            p = use(p, earlier)
        assert p.f < 0 and not p.ctx
        facts.append(p)
        print(k, W.total_lines, flush=True)
    return facts[-1]


def prove():
    final = assemble(modules)
    q, s, J, Q = vv(3190, 4)
    m = power(q, 8)
    K = power(q, 65536)
    N = lift_size(Q, floor_size(q))
    ground = base_laws(q, s, J, Q)
    wide = hyp(LE(num(16), q))
    limit = hyp(LE(K, CT.high))
    room = hyp(LT(mul(CT.high, mul(m, W.O)), CT.frm[1]))
    dq = hyp(dy(q))
    pq = proj(dq, 0)
    dm = grow_dy(Y.products(), dq, 3)
    pm = proj(dm, 0)
    _, _, derive = setup_normal()
    two = derive(twice(W.O), q, wide, pa(5, num(14)))
    large = lt_le(max0(W.O), le_le(two, grow_le(pq, 3)))
    mm = mul(m, m)
    mq = lt_le(pm, D.factor(pm, m))
    small = le_le(grow_le(pm, 13), limit)
    lower = le_le(two, grow_le(pq, 4))
    cap = le_le(D.left(Y.prod2(mm), D.times_r(lower, mq)), grow_le(lt_le(mq, D.factor(mq, mm)), 11))
    double = le_le(plus_bounds(D.factor(pm, m), D.factor(pm, m)), cap)
    hs = [*CT.guards, limit.f, room.f, *ground, wide.f]
    result = law(final, *CT.frm, q, s, J, Q, K, *map(hyp, CT.guards), small, le_le(cap, limit), pm, dm,
               large, room, *map(hyp, ground), wide, double, grow_le(mq, 12))
    assert result.f == conj(*probe_goals(K, N, m))
    return gens([*CT.frm, q, s, J, Q], intros(hs, result))


if __name__ == '__main__':
    run(prove)

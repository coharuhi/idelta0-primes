"""The interval induction, choice of padding and final contradiction with explicit local premises."""
from interval_bound import *
import interval_bound as IB


def global0():
    q, Q, b, A, J, e = IB.q, IB.Q, IB.b, IB.A0, IB.J, IB.e
    return [LT(W.Z, Q), LE(twice(Q), b), LT(b, mul(Q, twice(q))), LT(W.Z, A), LT(W.Z, IB.I), LT(W.Z, IB.L)]


def setup0():
    Q, b, A, J, e, C, v = IB.Q, IB.b, IB.A0, IB.J, IB.e, IB.C0, IB.v
    Z = W.Z
    x, y = IB.x0, IB.y0
    cover = Ball(x, twice(b), Bex(y, mul(Q, IB.r), AND(LT(y, b), R(x, y))))
    return [valid(J, Z, Z), Bex(v, IB.cap, root(J, Z, Z, v)), IF(cover, every([(v, IB.cap)], [root(J, Z, Z, v)],
            LE(mul(A, twice(b)), mul(Q, add(mul(C, v), e)))))]


def prove():
    q, Q, b, A, J, e, r, C = IB.q, IB.Q, IB.b, IB.A0, IB.J, IB.e, IB.r, IB.C0
    v = IB.v
    x, y = IB.x0, IB.y0
    Z, O = W.Z, W.O
    grid, guards = IB.grid, IB.guards
    params = IB.params[:-1]
    derive = IB.derive
    two = twice(O)
    good = hyp(LT(Z, b))
    collision = IB.collision
    total = hyp(IB.totality)
    pos, lo, hi, pa0, pi, pl = map(hyp, global0())
    enough = hyp(grid[0])
    data = [LT(Z, r), LE(b, mul(Q, r)), LE(mul(Q, r), add(b, Q))]
    supply = hyp(every([(r, suc(IB.ss))], data, conj(btests(), stests(), *setup0())))
    pads = apply(at(reuse.copy('padding'), b, q, Q), enough, pos, hi)
    theorem = at(reuse.copy('interval_bound'), *IB.frm, b, V(977), *params)

    def padded(lr, hr):
        sizes = split(hr, 3)
        lower, upper = sizes[1:]
        base, step, legal, exists, end = split(apply(inst(supply, r, lr), *sizes), 5)
        bound = D.from_succ(r, IB.ss, lr)
        rec = apply(at(theorem, r), *map(hyp, guards), enough, bound, *map(hyp, grid[2:]), base, step, hyp(-collision))
        result = use(at(rec, J), pa(15, J))
        final = many(result, (Z, pi), (Z, pl))

        def witness(ly, hit):
            return give(Bex(y, mul(Q, r), AND(LT(y, b), R(x, y))), y, lt_le(ly, lower), pair(ly, hit))
        covered = intro_all([(x, twice(b))], get(inst(total, x, hyp(LT(x, twice(b)))), y, witness))
        compare = use(end, covered)

        def impossible(lv, hv):
            upper0 = apply(inst(final, v, lv), legal, hv)
            lower0 = use(inst(compare, v, lv), hv)
            # 2b A <= Q(r A + (2J+2)e) <= (b+Q)A + Q A/2.
            estimate = derive(mul(A, twice(b)), mul(Q, add(mul(A, r), mul(twice(suc(J)), e))), lower0, P.scale(Q, upper0))
            price = hyp(grid[3])
            # Four copies imply 8 b A <= 7 b A.
            bad = derive(mul(A, b), Z, *([estimate] * 4), *([P.scale(A, upper)] * 4),
                  *([P.scale(Q, price)] * 2), *([P.scale(A, lo)] * 3))
            return prove_by_contra(-collision, L(pa(9, A), D.mul_l(pa0, good)), bad)
        return get(exists, v, impossible)
    conclusion = get(pads, r, padded)
    hs = [*guards, grid[0], *grid[2:], *global0(), supply.f]
    return gen(b, intro(good.f, gens([*IB.frm, V(977), *params], intros([*hs, total.f], conclusion))))


if __name__ == '__main__':
    init_int(sys.argv[1])
    emit_lk.finish(sys.argv[1], prove())

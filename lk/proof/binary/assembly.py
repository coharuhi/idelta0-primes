"""Isolate one remaining construction premise. Check the exact original doubling sentence as consequent."""
from interval_bound import *
import interval_bound as IB


def exists0(xs, f):
    for x in reversed(xs):
        f = W.E(x, f)
    return f


def open0(p, xs, fn):
    if not xs:
        return fn(p)
    return unpack(p, xs[0], lambda q: open0(q, xs[1:], fn))


def premises(p, goal):
    h = p.f
    out = []
    while h != goal:
        op, l, h = W.expr[h]
        assert op == '|'
        out.append(-l)
    return out


def prove():
    b, Z, O = IB.b, W.Z, W.O
    x, y = IB.x0, IB.y0
    positive = hyp(LT(Z, b))
    total = hyp(IB.totality)
    p = use(at(reuse.copy('reduction'), b), positive)
    small = use(at(reuse.copy('short_double'), b, *AC.frm), positive)
    args = [V(977), IB.q, IB.Q, IB.J, IB.I, IB.L, IB.K, V(976)]
    main = at(p, *AC.frm, *args)
    goal = IF(IB.totality, IB.collision)
    smallprem = premises(small, goal)
    largeprem = premises(main, goal)
    any0 = exists0(AC.frm, OR(conj(*smallprem), exists0(args, conj(*largeprem))))
    assume = hyp(W.A(b, chain(LT(O, b), IB.totality, any0)))

    def large0(lt):
        available = apply(at(assume, b), lt, total)

        def decode(choice):
            short = apply(small, *split(hyp(conj(*smallprem)), len(smallprem)), total)

            def full(data):
                return apply(main, *split(data, len(largeprem)), total)
            big = open0(hyp(exists0(args, conj(*largeprem))), args, full)
            return cases(choice, short, big)
        return open0(available, AC.frm, decode)

    def one0(bound):
        def read(x, lx):
            def identify(ly, data):
                small = H(flip(pa(1, O)), lt_le(ly, bound))
                zero = H(pa(3, O, Z), small)
                raw = D.from_succ(y, Z, zero)
                return rw(D.anti(raw, pa(5, y)), lambda t: R(x, t), data)
            return get(inst(total, x, lx), y, identify)
        lb = L(pa(1, b), D.add_l(b, positive))
        lz = lt_trans(positive, lb)
        diff = prove_by_contra(EQ(Z, b), L(hyp(EQ(Z, b)), positive), pa(15, b))
        return intro_exists(IB.collision, [(Z, lz), (b, lb), (Z, positive)], pack(read(Z, lz), read(b, lb), diff))
    result = by_cases(LT(O, b), large0, one0)
    conclusion = gen(b, intros([positive.f, total.f], result))
    return intro(assume.f, conclusion)


if __name__ == '__main__':
    init_int(sys.argv[1])
    emit_lk.finish(sys.argv[1], prove())

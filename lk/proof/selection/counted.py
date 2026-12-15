"""Count any flagged subset of the nonzero agreements using the decoder's sum."""
import roots as G, slots as Slots, factor as F
from anchor import *
from actual import *


def init_count(path):
    G.init_roots(path, False, True)
    S.Z, S.O = W.Z, W.O
    S.conditions = []
    S.notes = []
    S.tables = []
    S.limits = {}
    S.cap = V(500)
    G.flag = lambda t: R(address(11, [t]), W.Z)
    home = Actual({'flag': G.flag})
    ranks.h, ranks.B, ranks.U, ranks.m = Slots.h, Slots.q, Slots.U, Slots.m
    home.binder = lambda t: 27
    i = G.j
    S.limits[i] = G.m
    w = atom('flag', 1)
    count = Scan('count', i, [], w(i))
    G.counter = lambda t, x: count.table.graph([t], x)
    return home, count, w


def pivot(home, count, w, qsmall):
    t, r, i, v, u, m, q = G.t, G.r, G.j, G.v, G.u, G.m, G.q

    def goal(i):
        return Bex(t, i, AND(G.flag(t), Bex(u, q, AND(G.counter(t, u), LE(r, u)))))

    def claim(i):
        return implies(lt(r, count(i)), goal(i))

    def initial(e):
        zero = count.zero.use(e)
        gt = hyp(LT(r, e(count(W.Z))))
        return intro(gt.f, absurd(H(zero, gt), pa(5, r), goal(W.Z)))

    def advance(e, old):
        delta = count.step.use(e)
        lo, data = e.proof(count(i))
        x = e(count(i))
        cap = use(inst(at(home.limits[count.table], i), x, lo), data)
        full = right(pa(10, m), cap)
        high = D.H(flip(hyp(EQ(q, suc(m)))), D.bounded_succ(full))
        late = hyp(LT(r, e(count(suc(i)))))

        def hit(p):
            now = trans(delta, lift(value(e, w(i), p), lambda a: add(x, a)))
            le = D.from_succ(r, x, H(now, late))
            return give(goal(suc(i)), i, at(D.gt, i), pair(p,
                        give(Bex(u, q, AND(G.counter(i, u), LE(r, u))), x, high, pair(data, le))))

        def miss(p):
            now = combine(delta, lift(value(e, w(i), p), lambda a: add(x, a)), pa(1, x))
            back = use(old, H(now, late))
            return get(back, t, lambda l, d: give(goal(suc(i)), t, lt_trans(l, at(D.gt, i)), d))
        return intro(late.f, by_cases(G.flag(i), hit, miss))
    theorem = rolling([], i, m, claim(i), initial, advance)
    n = G.n
    valid = hyp(LT(n, suc(m)))
    small = hyp(LT(v, q))
    ans = inst(inst(theorem.pr, n, valid), v, lt_le(small, qsmall))
    return gen(r, intro_all([(n, suc(m)), (v, q)], ans))


def result(path):
    home, count, w = init_count(path)
    qsmall = assume('embed field', LE(G.q, home.B))
    all0 = G.common(pivot(home, count, w, qsmall))
    d, p, z, v = G.degree, G.P, G.Q, G.v
    diff = -Slots.pre(suc(d), p, z)
    fit = G.matches(p, z, d, G.m)
    graph = hyp(G.counter(G.m, v))
    small = hyp(LT(v, home.B))
    upper = use(inst(at(home.limits[count.table], G.m), v, small), graph)
    le = right(pa(10, G.m), upper)
    low = D.H(flip(hyp(EQ(G.q, suc(G.m)))), D.bounded_succ(le))
    high = hyp(LT(d, v))
    same = apply(many(all0, Slots.slot(d), Slots.code(p), Slots.code(z), (G.m, at(D.gt, G.m)), (v, low)),
               graph, high, hyp(fit))
    price = prove_by_contra(high.f, same, hyp(diff))
    goal = intro_all([(d, suc(G.h)), (p, G.K), (z, G.K)], intros([diff, fit],
         intro_all([(v, home.B)], intro(graph.f, price))))
    return Slots.theorem(home.close([], goal))


if __name__ == '__main__':
    W.finish(result(sys.argv[1]))

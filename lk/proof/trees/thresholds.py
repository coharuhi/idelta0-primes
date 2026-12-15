"""Recover a grid value from the threshold leaves. No division in the graph."""
from summed_tree import *
import summed_tree as ST


def begin(path):
    boot(path)
    global n, u, k, y, l, r, a, b, d, v, s, t, Z, O, fr, h, B, U, m, args, room, q, c, small, full, j, e, x, w
    n, u, k, y, l, r, a, b, d, v, s, t = vv(3300, 12)
    Z, O, fr, h, B, U, m, args, room, q, c, small, full, j = C.Z, C.O, C.fr, C.h, C.B, C.U, C.m, C.args, C.room, C.q, C.c, C.small, C.full, C.j
    e, x, w = V(3490), C.x, C.w


def threshold(s, f):
    return every([(j, q), (x, small)], [f(j, x)], AND(IF(LT(j, s), EQ(x, c)), IF(LE(s, j), EQ(x, Z))))


def recover(s, ls, f, rows, leaves):
    unique = rows[3]

    def where(t, val):
        return scan(f, t, val)

    def fixed(t):
        return EQ(v, mul(t, c))

    def info(t):
        return AND(IF(LE(t, s), fixed(t)), IF(LE(s, t), fixed(s)))

    def pred(t):
        return IF(LE(t, q), every([(v, full)], [where(t, v)], info(t)))
    lv = hyp(LT(v, full))
    at0 = trans(use(inst(rows[4], v, lv), hyp(where(Z, v))), flip(P.identity_eq(mul(Z, c), Z)))
    start = pair(intro(LE(Z, s), at0), intro(LE(s, Z), rw(flip(D.anti(hyp(LE(s, Z)), pa(5, s))), lambda i: EQ(v, mul(i, c)), at0)))
    base = intro(LE(Z, q), intro_all([(v, full)], intro(where(Z, v), start)))
    long = hyp(LE(suc(j), q))
    lj = lt_le(at(D.gt, j), long)
    old = use(hyp(pred(j)), weak_lt(lj))

    def before(lw, prev):
        known = use(inst(old, w, lw), prev)

        def now(lx, data):
            cur = apply(many(rows[5], (j, lj), (v, lv), (w, lw), (x, lx)), hyp(where(suc(j), v)), prev, data)
            small0, big0 = split(apply(many(leaves, (j, lj), (x, lx)), data))

            def pair_at(eq0, le, same):
                eq = trans(cur, P.both(eq0, le, add))
                return trans(eq, P.identity_eq(D.data(eq)[1], mul(same, c)))

            def under(less):
                up = D.discard(j, s, less)
                eq = pair_at(use(proj(known, 0), weak_lt(less)), use(small0, less), suc(j))
                differ = D.anti(up, hyp(LE(s, suc(j))))
                return pair(intro(up.f, eq), intro(LE(s, suc(j)), rw(differ, lambda i: fixed(i), eq)))

            def over(no):
                eq = pair_at(use(proj(known, 1), no), use(big0, no), s)
                empty = absurd(lt_le(at(D.gt, j), hyp(LE(suc(j), s))), no, fixed(suc(j)))
                return pair(intro(LE(suc(j), s), empty), intro(LE(s, suc(j)), eq))
            return by_cases(LT(j, s), under, over)
        return get(inst(rows[0], j, lj), x, now)
    res = get(at(rows[2], j), w, before)
    step = intro(long.f, intro_all([(v, full)], intro(where(suc(j), v), res)))
    final = use(at(induction(j, pred(j), base, step), q), pa(15, q))
    value = use(proj(use(inst(final, v, lv), hyp(where(q, v))), 1), ls)
    return intro_all([(v, full)], intro(where(q, v), value))


def values(y, s):
    return R(sums.address(27, [y]), s)


def exact_predicate():
    return every([(y, u), (s, suc(q))], [values(y, s)], threshold(s, f(Z, y)))


def prove():
    assumptions = array_props()
    laws = [*fr, LT(Z, u), *assumptions]
    moment = hyp(exact_predicate())
    source = apply(at(reuse.copy('summed_tree'), *args, n, u, e), *map(hyp, laws))
    ly, ls = hyp(LT(y, u)), hyp(LT(s, suc(q)))
    rows = atnode(Z, at(D.zgt, n), y, ly, *map(hyp, assumptions[:2]))
    flag = hyp(values(y, s))
    leaves = use(many(moment, (y, ly), (s, ls)), flag)
    proof = recover(s, D.from_succ(s, q, ls), f(Z, y), rows, leaves)
    exact = intro_all([(y, u), (s, suc(q))], intro(flag.f, proof))
    return gens([*args, n, u, e], intros([*laws, moment.f], pack(*split(source, 4), exact)))


if __name__ == '__main__':
    begin(sys.argv[1])
    W.finish(prove())

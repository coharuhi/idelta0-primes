"""Install digits, field operations and Horner evaluation as local functions."""
from definitions import *
import slots as S
import reuse


def ev(P, k, t):
    return ('eval', P, k, t)


def dig(P, i):
    return ('digit', P, i)


def formula(P, k, t, z):
    a = V(1840)
    return Bex(a, K, AND(S.trace(P, t, a, k), S.read(a, k, z)))
stages = ['evaluate', 'append', 'linear', 'quadratic', 'restriction', 'product', 'calibrate', 'basis', 'interpolate', 'grid', 'quotient', 'determined', 'matrix', 'columns', 'tabulate', 'plane', 'bivariate']


def init_stage(path, source=None):
    global pieces
    pieces = {}
    global h, q, U, m, K, Z, O, cap, base, first_, next_, L, initial, update, single, total
    global reg, exist, unique, ctx, prev, zero_, step_
    S.init_slots(path)
    h, q, U, m, K, Z, O = S.h, S.q, S.U, S.m, S.K, W.Z, W.O
    cap = suc(h)
    initial, update, single, total = S.initial, S.update, S.single, S.total
    ctx = [h, q, U, m]
    L = Language()
    for symbol in ['+', '*']:
        g = Predicate(symbol, 3, lambda x, y, z: graph(q, symbol, x, y, z), ctx)
        L.register(Function(symbol, (q, q), q, g, S.axioms[symbol + 't'], S.axioms[symbol + 'u']))
    L.register(Function('digit', (K, cap), q, Predicate('digit', 3, S.read, ctx), total, single))
    if source is None:
        _, exist, unique = split(S.unpacked('horner'), 3)
        reg = install()
        enter(reg)
        zero_, step_ = recurrence()
        base = pack(reg, zero_, step_)
    else:
        prev = S.unpacked(source)
        base = prev
        for n in reversed(stages[1:stages.index(source) + 1]):
            base, pieces[n] = split(base)
        reg, zero_, step_ = split(base, 3)
        enter(reg)


def enter(reg):
    exists, single = split(reg)
    L.register(Function('eval', (K, cap, q), q, Predicate('eval', 4, formula, ctx), exists, single))


def install():
    P, k, t, x, y, A, B = vv(1841, 7)
    box = [(P, K), (k, cap), (t, q)]
    z = V(1848)
    goal = Bex(z, q, formula(P, k, t, z))

    def found(la, history):
        value = many(total, (A, la), S.slot(k))
        return get(value, x, lambda lx, r: give(goal, x, lx,
            give(formula(P, k, t, x), A, la, pair(history, r))))
    all_ = S.close(box, get(many(exist, S.code(P), S.alphabet(t), S.slot(k)), A, found))

    def compare(la, aa, lb, bb):
        tr, rd = split(aa)
        ts, re = split(bb)
        same = apply(many(unique, S.code(P), S.alphabet(t), S.slot(k), (A, la), (B, lb)), tr, ts)
        both = inst(same, k, at(D.gt, k))
        a, b = V(1849), V(1850)

        def values(ax, by, r):
            da, db, eq = split(r, 3)
            l = apply(many(single, (A, la), S.slot(k), S.alphabet(x), (a, ax)), rd, da)
            u = apply(many(single, (B, lb), S.slot(k), (b, by), S.alphabet(y)), db, re)
            return combine(l, eq, u)
        return wrap_ex(both, [a, b], values)
    hx, hy = formula(P, k, t, x), formula(P, k, t, y)
    equal = get(hyp(hx), A, lambda *r: get(hyp(hy), B, lambda *s: compare(*r, *s)))
    return pair(all_, S.close(box + [(x, q), (y, q)], equal, [hx, hy]))


def scope(*bounds, start=2100):
    return Scope(L, q, S.axioms, bounds, start=start)


def eqn(x, y):
    return L.equation(x, y)


def recurrence():
    P, t, i, A, a, b, c, u, v, j = vv(1852, 10)
    lz = at(D.zgt, h)
    f = ev(P, Z, t)
    g = dig(P, Z)
    s = scope(lz)
    x, lx = s.arg(f)

    def first(la, info):
        history, read = split(info)

        def match(ba, bb, rows):
            da, db, e = split(rows, 3)
            first = apply(many(single, (A, la), (Z, lz), (x, lx), (a, ba)), read, da)
            return combine(first, e, flip(s.recognize(g, b, bb, db)))
        return wrap_ex(proj(history, 0), [a, b], match)
    proof = get(s.graph(f), A, first)
    start = S.close([(P, K), (t, q)], s.finish(s.write(f, g, proof)))
    li = hyp(LT(i, h))
    ii = lt_trans(li, at(D.gt, h))
    si = add_lt(li, O)
    s = scope(ii, si)
    out = ev(P, suc(i), t)
    val = ev(P, i, t)
    coeff = dig(P, suc(i))
    rhs = plus(coeff, times(t, val))
    z, lz = s.arg(out)
    s.val(rhs)

    def got(la, info):
        history, read = split(info)
        head, edges = split(history)
        LT(j, i)  # Keep the original unused guard declaration for stable numbering.
        short = pair(head, intro_all([(V(920), i)], inst(edges, V(920),
                        lt_trans(hyp(LT(V(920), i)), at(D.gt, i)))))

        def match(ba, bb, bc, bu, bv, rows):
            da, db, dc, mul_, add_, last_ = split(rows, 6)
            first = apply(many(single, (A, la), (suc(i), si), (z, lz), (a, ba)), read, da)
            coef = s.recognize(coeff, b, bb, db)
            earlier = give(formula(P, i, t, c), A, la, pair(short, dc))
            prev = s.recognize(val, c, bc, earlier)
            mul_ = rw(flip(prev), lambda y: graph(q, '*', t, y, u), mul_)
            mult = s.recognize(times(t, val), u, bu, mul_)
            add_ = rw(flip(coef), lambda y: graph(q, '+', y, u, v), add_)
            add_ = rw(flip(mult), lambda y: graph(q, '+', s.val(coeff), y, v), add_)
            return combine(first, last_, flip(s.recognize(rhs, v, bv, add_)))
        return wrap_ex(inst(edges, i, at(D.gt, i)), [a, b, c, u, v], match)
    step = get(s.graph(out), A, got)
    return start, S.close([(P, K), (i, h), (t, q)], s.finish(s.write(out, rhs, step)))


def begin(s, P, t):
    return s.read_eq(ev(P, Z, s.val(t)), dig(P, Z), many(zero_, s_arg(s, P, K), s.arg(t)))


def s_arg(s, v, b):
    return s.val(v), s.bound(v, b)


def advance(s, P, i, t, li):
    v = s.val(t)
    return s.read_eq(ev(P, suc(i), v), plus(dig(P, suc(i)), times(v, ev(P, i, v))),
                     many(step_, s_arg(s, P, K), (i, li), s.arg(t)))


if __name__ == '__main__':
    import sys
    init_stage(sys.argv[1])
    W.finish(S.theorem(base))

"""Positions 1 through H of a packed word. Position zero is unused."""
from field import *
import reuse


def start(path):
    global Ht, B, U, m, C, K, Z, O, two, cap, radix, addr, opread, frame, upd, single, total, empty, seed
    init(path)
    Z, O = W.Z, W.O
    two = twice(O)
    Ht, B, U, m, C = vv(1200, 5)
    K = mul(B, U)
    cap = suc(Ht)
    source = at(reuse.copy('tape'), Ht, B, U, m)
    frame = []
    for _ in range(4):
        cond = -W.expr[source.f][1]
        frame.append(cond)
        source = use(source, hyp(cond))
    seed, upd, single, total = split(source, 4)
    # Extract the read predicate from the totality clause of the digit proof.
    data = -W.expr[-total.f][2]
    data = W.expr[data][2]
    data = -W.expr[-data][2]
    data = W.expr[data][2]
    data = W.expr[data][2]
    opread = -W.expr[-data][2]
    assert total.f == Ball(V(8), K, Ball(V(9), cap, Bex(V(5), B, opread)))
    pos = le_lt(pa(5, Ht), hyp(LT(Ht, m)))
    radix = H(flip(hyp(EQ(B, suc(m)))), at(D.zgt, m))

    def found(lt, info):
        return le_lt(pa(5, V(1222)), lt)
    empty = get(inst(seed, Z, radix), V(1222), found)


def read(w, i, v):
    return W.sub(W.sub(W.sub(opread, V(8), w), V(9), suc(i)), V(5), v)


def genframe(res):
    return gens([Ht, B, U, m], intros(frame, res))


def guard(t, b):
    return t, hyp(LT(t, b))


def close(args, hs, p):
    return intro_all(args, intros(hs, p))


def le_cap(n, p):
    return D.from_succ(n, Ht, p)


def plus_lt(le, l):
    return lt_le(l, le)  # l:a<b with b<=c


def nth(w, lw, i, li):
    return many(total, (w, lw), (suc(i), add_lt(li, O)))


def store(w, lw, i, li, v, lv):
    return many(upd, (i, li), (w, lw), (v, lv))


def keep(prefix, j, ji, v, lv, g):
    return use(many(prefix, (suc(j), add_lt(ji, O)), (v, lv)), g)


def same(w, lw, i, li, v, lv, x, lx, g, f):
    return apply(many(single, (w, lw), (suc(i), add_lt(li, O)), (v, lv), (x, lx)), g, f)


def saved(w, n, z, t):
    j, v = vv(1210, 2)
    return Ball(j, n, Ball(v, B, IF(read(w, j, v), read(z, add(t, j), v))))


def leftpart(w, n, z):
    j, v = vv(1210, 2)
    return Ball(j, n, Ball(v, B, IF(read(w, j, v), read(z, j, v))))


def join(w, n, y, k):
    z = V(1212)
    return Bex(z, K, AND(leftpart(w, n, z), saved(y, k, z, n)))


def prove():
    w, y, n, k, z, d, x, j, v = vv(1225, 7) + vv(1210, 2)
    lw, ly = hyp(LT(w, K)), hyp(LT(y, K))

    def I(k):
        return IF(LT(add(n, k), cap), join(w, n, y, k))

    def every(n, w, g):
        return close([(j, n), (v, B)], [read(w, j, v)], g)
    left = every(n, w, hyp(read(w, j, v)))
    base_right = every(Z, y, absurd(hyp(LT(j, Z)), pa(5, j), read(w, add(n, j), v)))
    base = intro(LT(add(n, Z), cap), give(join(w, n, y, Z), w, lw, pair(left, base_right)))
    lim = hyp(LT(add(n, suc(k)), cap))
    fit = use(at(D.pred, add(n, k), Ht), L(flip(pa(2, n, k, O)), lim))
    nk = right(pa(3, k, n), D.in_sum(k, n))
    kh = le_lt(nk, fit)
    before = use(hyp(I(k)), lt_trans(fit, at(D.gt, Ht)))

    def advance(lz, parts, lx, digit):
        old, previous = split(parts)
        lv = hyp(LT(v, B))

        def write(ld, both):
            last_, prefix = split(both)
            jn = hyp(LT(j, n))
            src = use(many(old, (j, jn), (v, lv)), hyp(read(w, j, v)))
            a = every(n, w, keep(prefix, j, lt_le(jn, D.in_sum(n, k)), v, lv, src))
            jk = hyp(LT(j, k))
            prev = use(many(previous, (j, jk), (v, lv)), hyp(read(y, j, v)))
            less = keep(prefix, add(n, j), D.add_l(n, jk), v, lv, prev)
            eq = hyp(EQ(j, k))
            at_k = rw(eq, lambda i: read(y, i, v), hyp(read(y, j, v)))
            value = same(y, ly, k, kh, x, lx, v, lv, digit, at_k)
            at_j = rw(flip(eq), lambda i: read(d, add(n, i), v), rw(value, lambda t: read(d, add(n, k), t), last_))
            res = cases(use(at(D.last, j, k), hyp(LT(j, suc(k)))), less, at_j)
            b = every(suc(k), y, res)
            return give(join(w, n, y, suc(k)), d, ld, pair(a, b))
        return get(store(z, lz, add(n, k), fit, x, lx), d, write)
    step = intro(lim.f, get(before, z, lambda *a: get(nth(y, ly, k, kh), x, lambda *b: advance(*a, *b))))
    return genframe(intro_all([(w, K), (y, K)], gen(n, induction(k, I(k), base, step))))


if __name__ == '__main__':
    start(sys.argv[1])
    W.finish(prove())

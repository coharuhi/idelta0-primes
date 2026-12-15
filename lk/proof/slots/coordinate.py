"""Supply the two coordinate systems. Only a linear list of seed slots is required."""
from cells import *
import cells as C, product as PP, column
from common_anchor import parts
import span


def declare0():
    global h, B, U, m, K, Z, O, M, N, J, Q, n, w, s, cur, params, limit
    h, B, U, m, K, Z, O = A.h, A.B, A.U, A.m, A.K, W.Z, W.O
    M, N, J, Q = C.params
    n, w, s, cur = vv(3050, 4)
    params = [*A.pars, *C.params, n, w, s, cur]
    limit = mul(Q, J)


def source(i, d):
    return R(sums.address(4, [i]), d)


def index(t, a):
    return add(mul(J, a), t)


def position(t, a, i):
    return source(index(t, a), i)


def label(v, j, a):
    return column.graph(n, Q, v, j, a)


def selected0(t, a):
    v = V(3054)
    return Bex(v, B, AND(T.read(s, t, v), label(v, cur, a)))


def replace(l, r):
    try:
        tag, xs = parts(l)
    except (ValueError, AssertionError, IndexError):
        return R(l, r)
    if r == Z:
        if tag == 1:
            return read(w, *xs)
        if tag == 2:
            return position(*xs)
        if tag == 3:
            return selected0(*xs)
    return R(l, r)


def move(eq, fn, f):
    j = V(3088)
    return cut(eq, cut(f, W.subst_lemma(j, fn(j), *D.data(eq))))


def need0():
    k, l, i, j = vv(3055, 4)
    return [Ball(k, limit, Bex(i, N, AND(Y.dy(i), source(k, i)))),
        Ball(k, limit, Ball(i, N, Ball(j, N, chain(source(k, i), source(k, j), EQ(i, j))))),
        Ball(k, limit, Ball(l, limit, Ball(i, N, chain(source(k, i), source(l, i), EQ(k, l)))))]


def prove():
    t, a, j, i, f, b, l, k = vv(3023, 8)
    z, P0, x, p = vv(3031, 4)
    frame = [*T.frame, LE(J, h), LT(w, K), LT(M, B), trace(w, J, O, M)]
    rest = [LT(Z, n), LT(Z, Q), LT(Z, J), LT(s, K), *need0()]
    jh, lw, mb, tape = map(hyp, frame[4:])
    pn, pq, pj, ls, provide, one, distinct = map(hyp, rest)
    tm, nt, onto, apart, total = split(apply(at(reuse.copy('rankslots'), *A.pars, w, J, M), *map(hyp, frame)), 5)
    lt, la, lj, li, lf, lb, ll, lk = [hyp(LT(q, r)) for q, r in zip([t, a, j, i, f, b, l, k], [J, Q, M, N, J, Q, M, N])]

    def small(t, lt):
        return le_lt(le_le(weak_lt(lt), jh), at(D.gt, h))
    short0 = intro_all([(t, J)], get(inst(total, t, lt), j,
                  lambda lj, pr: give(Bex(j, M, AND(Y.dy(j), read(w, t, j))), j, lj, pr)))
    same = apply(many(T.single, (w, lw), (t, small(t, lt)), (j, lt_trans(lj, mb)), (l, lt_trans(ll, mb))), hyp(read(w, t, j)), hyp(read(w, t, l)))
    short1 = intro_all([(t, J), (j, M), (l, M)], intros([read(w, t, j), read(w, t, l)], same))
    diff = apply(many(apart, (t, lt), (f, lf), (j, lt_trans(lj, mb))), hyp(read(w, t, j)), hyp(read(w, f, j)))
    short2 = intro_all([(t, J), (f, J), (j, M)], intros([read(w, t, j), read(w, f, j)], diff))

    def inside(t, a, lt, la):
        top = H(flip(D.succmul(J, a)), D.add_l(mul(J, a), lt))
        return H(pa(12, J, Q), lt_le(top, D.times_l(pj, D.discard(a, Q, la))))
    left0 = index(t, a), inside(t, a, lt, la)
    right0 = index(f, b), inside(f, b, lf, lb)
    slot0 = intro_all([(t, J), (a, Q)], get(inst(provide, *left0), i, lambda li, g: give(Bex(i, N, AND(Y.dy(i), position(t, a, i))), i, li, g)))
    unique = many(one, left0, (i, li), (k, lk))
    slot1 = intro_all([(t, J), (a, Q), (i, N), (k, N)], unique)
    args = [position(t, a, i), position(f, b, i)]
    eq = apply(many(distinct, left0, right0, (i, li)), *map(hyp, args))
    cp = PP.Parts(left0[0], J, pj, (t, a), (lt, la), refl(left0[0]))
    dp = PP.Parts(left0[0], J, pj, (f, b), (lf, lb), eq)
    slot2 = intro_all([(t, J), (a, Q), (f, J), (b, Q), (i, N)], intros(args, pair(*cp.same(dp))))
    labels = apply(at(reuse.copy('column'), n, Q), pn, pq)
    v, u = vv(3060, 2)
    read0 = hyp(T.read(s, t, v))
    lv = hyp(LT(v, B))

    def identify(t, lt, a):
        def found(lu, data):
            eq = T.same(s, ls, t, lt_le(lt, jh), u, lu, v, lv, proj(data, 0), read0)
            return move(eq, lambda g: label(g, cur, a), proj(data, 1))
        f = selected0(t, a)
        g = label(v, cur, a)
        return equiv(f, g, get(hyp(f), u, found), give(f, v, lv, pair(read0, hyp(g))))

    def compare(lv0, e):
        h0 = identify(t, lt, a)
        h1 = identify(t, lt, b)
        single = proj(proj(at(labels, v), 1), 0)
        proof = apply(many(at(single, cur), (a, la), (b, lb)), use(proj(h0, 0), hyp(selected0(t, a))), use(proj(h1, 0), hyp(selected0(t, b))))
        return cut(lv0, cut(e, proof))
    col = get(many(T.total, (s, ls), (suc(t), add_lt(lt_le(lt, jh), O))), v, compare)
    row1 = intro_all([(t, J), (a, Q), (b, Q)], intros([selected0(t, a), selected0(t, b)], col))
    supplied = [short0, short1, short2, slot0, slot1, slot2, row1]
    result = apply(at(expand.copy('cells', replace, lambda j: 3100 if j == 2000 else j), *C.params, z, P0, x, p), *supplied)
    eqs = intro_all([(t, J), (v, B), (a, Q)], intro(read0.f, identify(t, lt, a)))

    def have(lv, r):
        return give(Bex(v, B, T.read(s, t, v)), v, lv, r)
    each = intro_all([(t, J)], get(many(T.total, (s, ls), (suc(t), add_lt(lt_le(lt, jh), O))), v, have))
    facts = pack(tm, short0, short1, short2, each, eqs, labels, gens([z, P0, x, p], result))
    return gens(params, intros([*frame, *rest], facts))


if __name__ == '__main__':
    init(sys.argv[1])
    declare0()
    W.finish(prove())

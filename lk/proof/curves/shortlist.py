"""Count agreements on all nonzero inputs, using space only for a short
increasing list. There is no assumption bounding the size by a power of h."""
import roots as G
import slots as S
import smooth
from slots import *


def init_list(path):
    global Z, O, h, q, K, m, flag, k, t, n, v, r, u, degree, P0, Q0, read
    global Y, i, x, j, y, W0, W1, l, a, b, c, e, g, f, A, B, C, L0
    G.init_roots(path, short=reach)
    Z, O, h, q, K, m, flag = G.Z, G.O, G.h, G.q, G.K, G.m, G.flag
    k, t, n, v, r, u, degree, P0, Q0 = G.k, G.t, G.n, G.v, G.r, G.u, G.degree, G.P, G.Q
    Y, i, x, j, y, W0, W1, l, a, b, c, e, g, f, A, B, C, L0 = vv(1050, 18)
    read = S.read


def prior(y0, i0, x0):
    return Ball(j, i0, Ball(y, q, IF(read(y0, j, y), LT(y, x0))))


def row(y0, i0, n):
    return Ball(x, q, IF(read(y0, i0, x), conj(LT(x, n), flag(x), prior(y0, i0, x))))


def valid(y0, n, v):
    return Ball(i, v, row(y0, i, n))


def reach(n, v):
    return AND(LT(v, suc(suc(h))), Bex(Y, K, valid(Y, n, v)))


def exact(n, v):
    return AND(reach(n, v), -reach(n, suc(v)))


def close_row(y0, i0, p):
    return close([(x, q)], p, [read(y0, i0, x)])


def drop():
    # r<v: the entry at r is an agreement with at least r earlier agreements.
    claim = hyp(reach(n, v))
    small, ws = split(claim)
    rv = hyp(LT(r, v))
    rh = lt_le(rv, D.from_succ(v, suc(h), small))
    ans = Bex(t, n, AND(flag(t), reach(t, r)))

    def word(ly, list_):
        def read_t(lt, digit):
            ln, hit, ordered = split(use(many(list_, (r, rv), (t, lt)), digit), 3)
            ir = hyp(LT(i, r))
            old = use(many(list_, (i, lt_trans(ir, rv)), alphabet(x)), hyp(read(W0, i, x)))
            left = use(many(ordered, (i, ir), alphabet(x)), hyp(read(W0, i, x)))
            part = close([(i, r)], close_row(W0, i, pair(left, proj(old, 1))))
            early = pair(lt_trans(rv, small), give(Bex(Y, K, valid(Y, t, r)), W0, ly, part))
            return give(ans, t, ln, pair(hit, early))
        return cut(ly, get(present(W0, r, rh), t, read_t))
    proof = get(ws, W0, word)
    return gens([n, v, r], intros([claim.f, rv.f], proof))


def pivot(drop_):
    # Interface to exactly the same induction as the longer counter.
    qv = hyp(LT(v, q))
    c = hyp(reach(n, v))
    rv = hyp(LT(r, v))
    pick = apply(at(drop_, n, v, r), c, rv)
    goal = Bex(t, n, AND(flag(t), Bex(u, q, AND(reach(t, u), LE(r, u)))))

    def witness(lt, info):
        f, pre = split(info)
        before = give(Bex(u, q, AND(reach(t, u), LE(r, u))), r, lt_trans(rv, qv), pair(pre, pa(15, r)))
        return give(goal, t, lt, pair(f, before))
    return gen(r, close([(n, suc(m)), (v, q)], get(pick, t, witness), [c.f, rv.f]))


def mono():
    # Prefix restriction of a list, possibly relaxing its upper endpoint.
    ln, lv, cert = map(hyp, [LE(n, a), LE(b, v), reach(n, v)])
    small, ws = split(cert)

    def word(ly, list_):
        iv = lt_le(hyp(LT(i, b)), lv)
        old = use(many(list_, (i, iv), alphabet(x)), hyp(read(W0, i, x)))
        new = pair(lt_le(proj(old, 0), ln), proj(old, 1))
        return give(Bex(Y, K, valid(Y, a, b)), W0, ly, close([(i, b)], close_row(W0, i, new)))
    return gens([n, v, a, b], intros([ln.f, lv.f, cert.f], pair(le_lt(lv, small), get(ws, W0, word))))


def mono_(rule, n, v, a, b, p, ln=None, lv=None):
    return apply(at(rule, n, v, a, b), ln or pa(15, n), lv or pa(15, v), p)


def append():
    # Append n at slot r. Slots 0..r-1 keep their meanings.
    ln = hyp(LT(n, m))
    nq = lt_trans(ln, H(flip(hyp(EQ(q, suc(m)))), at(D.gt, m)))
    rh = hyp(LT(r, suc(h)))
    ws = hyp(reach(n, r))
    new = reach(suc(n), suc(r))

    def word(ly, list_):
        def after(lz, at_r, older):
            def reverse(j, y, lj, ly_, d):
                if older is None:
                    return absurd(H(er, lj), pa(5, j), read(W0, j, y))

                def prev(la, rd):
                    corr = older(j, lj, a, la, rd)
                    same = unique(W1, j, lt_trans(lj, rh), (a, la), (y, ly_), corr, d)
                    return rw(same, lambda u: read(W0, j, u), rd)
                return get(present(W0, j, lt_trans(lj, rh)), a, prev)
            ir = hyp(LT(i, r))
            xx = hyp(read(W1, i, x))
            old = reverse(i, x, ir, alphabet(x)[1], xx)
            xn, f, ord_ = split(use(many(list_, (i, ir), alphabet(x)), old), 3)
            ji = hyp(LT(j, i))
            prev = reverse(j, y, lt_trans(ji, ir), alphabet(y)[1], hyp(read(W1, j, y)))
            lt = use(many(ord_, (j, ji), alphabet(y)), prev)
            old2 = close([(j, i), (y, q)], lt, [read(W1, j, y)])
            left = close_row(W1, i, pack(lt_trans(xn, at(D.gt, n)), f, old2))
            jr = hyp(LT(j, r))
            below = close([(i, r), (x, q)], xn, [read(W1, i, x)])
            inside = use(many(below, (j, jr), alphabet(y)), hyp(read(W1, j, y)))
            rows = close([(j, r), (y, q)], inside, [read(W1, j, y)])
            nx = unique(W1, r, rh, (n, nq), alphabet(x), at_r, hyp(read(W1, r, x)))
            info = rw(nx, lambda v: conj(LT(v, suc(n)), flag(v), prior(W1, r, v)),
                    pack(at(D.gt, n), hyp(flag(n)), rows))
            right = rw(flip(hyp(EQ(i, r))), lambda j: row(W1, j, suc(n)), close_row(W1, r, info))
            li = hyp(LT(i, suc(r)))
            good = close([(i, suc(r))], cases(use(at(D.last, i, r), li), left, right))
            out = give(Bex(Y, K, valid(Y, suc(n), suc(r))), W1, lz, good)
            return cut(lz, cut(ly, pair(add_lt(rh, O), out)))
        er = hyp(EQ(r, Z))

        def zero(lz, d):
            rd = rw(flip(er), lambda t: read(W1, t, n), d)
            return after(lz, rd, None)
        ini = get(inst(S.initial, n, nq), W1, zero)

        def positive(pos):
            def at_p(u, e):
                index = trans(pa(3, u, O), e)
                small = use(at(D.pred, u, h), L(flip(index), rh))
                upd = many(S.update, (u, small), (W0, ly), (n, nq))

                def written(lz, info):
                    last_, old = split(info)
                    rd = rw(index, lambda t: read(W1, t, n), last_)

                    def preserve(j, lj, y, ly, d):
                        return use(many(old, (j, H(flip(index), lj)), (y, ly)), d)
                    return after(lz, rd, preserve)
                return get(upd, W1, written)
            return smooth.gap_le(O, r, l, use(pa(7, r), pos), at_p)
        return tri(r, Z, lambda bad: absurd(bad, pa(5, r), new), lambda _: ini, positive)
    return close([(n, m), (r, suc(h))], get(proj(ws, 1), W0, word), [ws.f, flag(n)])


def limit(rule):
    le = hyp(LT(n, suc(m)))
    iv = hyp(LT(v, q))
    hits = hyp(reach(n, v))
    high = hyp(LT(degree, v))
    diff = hyp(-pre(suc(degree), P0, Q0))
    covers = close([(G.idx, n)], hyp(flag(G.idx)), [flag(G.idx)])
    fail = apply(many(rule, slot(degree), code(P0), code(Q0), (n, le), (v, iv)), hits, high, covers)
    cap = prove_by_contra(high.f, fail, diff)
    return close([(n, suc(m)), (v, q)], cap, [hits.f])


def initial(drop_):
    head = inst(S.initial, Z, lt_trans(pa(6), S.axioms['size']))

    def make(ly, _):
        vacuous = close([(i, Z)], absurd(hyp(LT(i, Z)), pa(5, i), row(W0, i, Z)))
        return pair(at(D.zgt, suc(h)), give(Bex(Y, K, valid(Y, Z, Z)), W0, ly, vacuous))
    zero = get(head, W0, make)
    bad = hyp(reach(Z, suc(Z)))
    found = apply(at(drop_, Z, suc(Z), Z), bad, at(D.gt, Z))
    nope = get(found, t, lambda lt, _: prove_by_contra(bad.f, lt, pa(5, t)))
    # The impossibility is first derived with the witness still present.
    return pair(zero, prove_by_contra(bad.f, bad, nope))


def next_value(drop_, weaken, more, cap):
    iv = hyp(LT(v, q))
    nm = hyp(LT(n, m))
    cur = hyp(exact(n, v))
    yes, no = split(cur)
    vd = use(many(cap, (n, lt_trans(nm, at(D.gt, m))), (v, iv)), yes)
    vh = le_lt(vd, hyp(LT(degree, suc(h))))

    def increment():
        ok = apply(many(more, (n, nm), (v, vh)), yes, hyp(flag(n)))
        bad = hyp(reach(suc(n), suc(suc(v))))
        found = apply(at(drop_, suc(n), suc(suc(v)), suc(v)), bad, at(D.gt, suc(v)))

        def fail(lt, info):
            return mono_(weaken, t, suc(v), n, suc(v), proj(info, 1), D.from_succ(t, n, lt))
        wrong = get(found, t, fail)
        return intro(flag(n), pair(ok, prove_by_contra(bad.f, wrong, no)))

    def stay():
        ok = mono_(weaken, n, v, suc(n), v, yes, weak_lt(at(D.gt, n)))
        bad = hyp(reach(suc(n), suc(v)))
        found = apply(at(drop_, suc(n), suc(v), v), bad, at(D.gt, v))

        def fail(lt, info):
            f, earlier = split(info)

            def less(tn):
                extended = apply(many(more, (t, lt_trans(tn, nm)), (v, vh)), earlier, f)
                return mono_(weaken, suc(t), suc(v), n, suc(v), extended, D.discard(t, n, tn))

            def equal(same):
                return absurd(rw(same, flag, f), hyp(-flag(n)), reach(n, suc(v)))
            return D.with_le(D.from_succ(t, n, lt), less, equal)
        wrong = get(found, t, fail)
        return intro(-flag(n), pair(ok, prove_by_contra(bad.f, wrong, no)))
    return close([(n, m), (v, q)], pair(increment(), stay()), [cur.f])


def existence(zero, nxt, cap):
    def goal(n):
        return Bex(v, q, exact(n, v))

    def I(n):
        return IF(LT(n, suc(m)), goal(n))
    qp = lt_trans(pa(6), S.axioms['size'])
    base = intro(LT(Z, suc(m)), give(goal(Z), Z, qp, zero))
    cond = hyp(LT(suc(n), suc(m)))
    nm = use(at(D.pred, n, m), cond)
    below = lt_trans(nm, at(D.gt, m))
    old = use(hyp(I(n)), below)

    def advance(lv, cur):
        d = use(many(cap, (n, below), (v, lv)), proj(cur, 0))
        vsmall = le_lt(d, hyp(LT(degree, suc(h))))
        vm = lt_le(vsmall, D.discard(h, m, hyp(LT(h, m))))
        inc, stay = split(use(many(nxt, (n, nm), (v, lv)), cur))
        return by_cases(flag(n), lambda p: give(goal(suc(n)), suc(v), G.range_lt(v, vm), use(inc, p)),
                        lambda p: give(goal(suc(n)), v, lv, use(stay, p)))
    return induction(n, I(n), base, intro(cond.f, get(old, v, advance)))


def uniqueness(mono):
    left, right = map(hyp, [exact(n, v), exact(n, u)])

    def smaller(lt):
        val = mono_(mono, n, u, n, suc(v), proj(right, 0), None, D.discard(v, u, lt))
        return absurd(val, proj(left, 1), EQ(v, u))

    def larger(lt):
        val = mono_(mono, n, v, n, suc(u), proj(left, 0), None, D.discard(u, v, lt))
        return absurd(val, proj(right, 1), EQ(v, u))
    val = tri(v, u, smaller, lambda p: p, larger)
    return close([(n, suc(m)), (v, q), (u, q)], val, [left.f, right.f])


def prove():
    short = drop()
    count = G.common(pivot(short))
    cap = limit(count)
    zero = initial(short)
    inc = append()
    weak = mono()
    step = next_value(short, weak, inc, cap)
    tot = existence(zero, step, cap)
    det = uniqueness(weak)
    return theorem(close([(degree, suc(h)), (P0, K), (Q0, K)], pack(cap, zero, step, tot, det),
                         [-pre(suc(degree), P0, Q0)]))


if __name__ == '__main__':
    init_list(sys.argv[1])
    W.finish(prove())

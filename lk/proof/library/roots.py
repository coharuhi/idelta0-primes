"""The degree bound on a counted subset of the nonzero agreements.
Specialize the old column counter to agreements in the direct version."""
from slots import *
import slots as S
import factor as F
import inst as change


def init_roots(path, direct=True, short=None):
    global h, q, K, m, Z, O, read, down, undo, span, flag, counter, frame, recurrence
    global degree, P, Q, col, t, j, k, n, v, u, w, r, A0, B0, a, b, idx, P0, Q0, l, Y
    F.init_factor(path, 'factor')
    h, q, m, K, Z, O, read = S.h, S.q, S.m, S.K, S.Z, S.O, S.read
    _, _, undo, down = split(F.full, 4)
    degree, P, Q, col, t, j, k, n, v, u, w, r, A0, B0, a, b, idx, P0, Q0, l, Y = vv(1000, 21)
    span = O
    for _ in range(16):
        span = mul(h, span)
    flag = (lambda i: F.agree(P, Q, suc(i), degree)) if direct else (lambda i: R(i, col))
    if short is not None:
        counter = short
        return
    if direct:
        cert = change.copy('count16', lambda i, p: flag(i))
    else:
        cert = reuse.copy('count16')
    frame = apply(at(cert, h, q, S.U, m, col), *map(hyp, S.A0.conditions()))
    tot, ini, cap, step = split(frame, 4)
    # Read the concrete count formula from the statement of totality.
    tt, yy = V(130), V(6)
    body = -W.expr[-W.expr[-W.expr[-tot.f][2]][2]][2]
    counter = lambda i, v: sub(sub(body, tt, i), yy, v)
    assert tot.f == A(tt, Bex(yy, q, counter(tt, yy)))
    recurrence = tot, ini, cap, step


def range_lt(i, lt):
    return H(flip(hyp(EQ(q, suc(m)))), add_lt(lt, O))


def find_last():
    # If the count exceeds r, one occurrence has prefix count >=r.
    tot, ini, cap, step = recurrence

    def goal(i):
        return Bex(t, i, AND(flag(t), Bex(u, q, AND(counter(t, u), LE(r, u)))))

    def claim(i):
        return IF(LT(i, suc(m)), Ball(v, q, chain(counter(i, v), LT(r, v), goal(i))))

    def close_(i, res):
        return intro(LT(i, suc(m)), close([(v, q)], res, [counter(i, v), LT(r, v)]))
    lv = hyp(LT(v, q))
    high = hyp(LT(r, v))
    start = use(inst(ini, v, lv), hyp(counter(Z, v)))
    base = close_(Z, absurd(H(start, high), pa(5, r), goal(Z)))
    lj = hyp(LT(suc(j), suc(m)))
    jm = use(at(D.pred, j, m), lj)
    js = lt_le(jm, hyp(LE(m, span)))
    act = use(inst(step, j, js), range_lt(j, jm))

    def advance(lw, data):
        before, stay = split(apply(many(act, (w, lw), (v, lv)), data, hyp(counter(suc(j), v))))

        def hit(e):
            le = D.from_succ(r, w, H(flip(use(before, e)), high))
            return give(goal(suc(j)), j, at(D.gt, j), pair(e,
                      give(Bex(u, q, AND(counter(j, u), LE(r, u))), w, lw, pair(data, le))))

        def miss(no):
            greater = H(flip(use(stay, no)), high)
            prev = apply(inst(use(hyp(claim(j)), lt_trans(jm, at(D.gt, m))), w, lw), data, greater)
            return get(prev, t, lambda lt, body: give(goal(suc(j)), t, lt_trans(lt, at(D.gt, j)), body))
        return by_cases(flag(j), hit, miss)
    nxt = close_(suc(j), get(at(tot, j), w, advance))
    return gen(r, induction(j, claim(j), base, nxt))


def matches(P, Q, k, j):
    return Ball(idx, j, IF(flag(idx), F.agree(P, Q, suc(idx), k)))


def count_rule(k, P, Q, n, v):
    return [counter(n, v), LT(k, v), matches(P, Q, k, n)]


def common(last_occurrence):
    # This induction uses one counter for all degrees, including descendants.
    def args():
        return [(P0, K), (Q0, K), (n, suc(m)), (v, q)]

    def claim(k):
        res = chain(*count_rule(k, P0, Q0, n, v), pre(suc(k), P0, Q0))
        for x, bnd in reversed(args()):
            res = Ball(x, bnd, res)
        return IF(LT(k, suc(h)), res)

    def close_(k, ans):
        return intro(LT(k, suc(h)), close(args(), ans, count_rule(k, P0, Q0, n, v)))

    def reduce(k0, fn):
        c, high, hit = map(hyp, count_rule(k0, P0, Q0, n, v))
        le = hyp(LT(n, suc(m)))
        pick = apply(many(at(last_occurrence, k0), (n, le), alphabet(v)), c, high)

        def take(lt, info):
            flagged, earlier = split(info)
            tm = lt_le(lt, D.from_succ(n, m, le))
            common = use(inst(hit, t, lt), flagged)
            return wrap_ex(common, [A0, B0], lambda la, lb, events:
                    fn(lt, tm, hit, earlier, la, lb, *split(events, 3)))
        return get(pick, t, take)

    def constant(lt, tm, hit, earlier, la, lb, p1, p2, ab):
        i = V(921)
        small = hyp(LT(i, suc(Z)))
        same = D.anti(D.from_succ(i, Z, small), pa(5, i))
        fst = rw(flip(same), lambda x: eq(x, A0, B0), ab)
        word = intro_all([(i, suc(Z))], fst)
        return apply(many(undo, (Z, at(D.zgt, h)), code(P0), code(Q0),
                    (A0, la), (B0, lb), (suc(t), range_lt(t, tm))), p1, p2, word)
    base = close_(Z, reduce(Z, constant))
    lk = hyp(LT(suc(k), suc(h)))
    less = use(at(D.pred, k, h), lk)
    prior = use(hyp(claim(k)), lt_trans(less, at(D.gt, h)))

    def lower(lt, tm, hit, earlier, la, lb, p1, p2, ab):
        # t is the removed point. All active positions below t still agree.
        jt = hyp(LT(idx, t))
        jm = lt_trans(jt, tm)
        unequal = hyp(EQ(suc(idx), suc(t)))
        neq = prove_by_contra(unequal.f, H(flip(unequal), add_lt(jt, O)), pa(15, suc(idx)))
        old = use(inst(hit, idx, lt_trans(jt, lt)), hyp(flag(idx)))
        transferred = apply(many(down, (k, less), code(P0), code(Q0), (A0, la), (B0, lb),
                (suc(t), range_lt(t, tm)), (suc(idx), range_lt(idx, jm))), p1, p2, ab, neq, old)
        smaller = close([(idx, t)], transferred, [flag(idx)])

        def advance(lu, info):
            c, big = split(info)
            high = lt_le(at(D.gt, k), big)
            first = apply(many(prior, (A0, la), (B0, lb), (t, lt_trans(tm, at(D.gt, m))), (u, lu)), c, high, smaller)
            i = V(921)
            ii = hyp(LT(i, suc(suc(k))))
            pre = inst(first, i, hyp(LT(i, suc(k))))
            end = rw(flip(hyp(EQ(i, suc(k)))), lambda j: eq(j, A0, B0), ab)
            word = intro_all([(i, suc(suc(k)))], cases(use(at(D.last, i, suc(k)), ii), pre, end))
            return apply(many(undo, (suc(k), lk), code(P0), code(Q0), (A0, la), (B0, lb),
                          (suc(t), range_lt(t, tm))), p1, p2, word)
        return get(earlier, u, advance)
    nxt = close_(suc(k), reduce(suc(k), lower))
    return induction(k, claim(k), base, nxt)


def answer(direct):
    pick = find_last()
    all_ = common(pick)
    bound = D.bounded_succ(pa(15, m))
    vd = hyp(LT(degree, v))
    vals = hyp(counter(m, v))
    if direct:
        covers = close([(idx, m)], hyp(flag(idx)), [flag(idx)])
    else:
        covers = hyp(matches(P, Q, degree, m))
    same = apply(many(all_, slot(degree), code(P), code(Q), (m, bound), alphabet(v)), vals, vd, covers)
    diff = -pre(suc(degree), P, Q)
    limited = prove_by_contra(vd.f, same, hyp(diff))
    cap = close([(v, q)], limited, [counter(m, v)])
    hs = [diff] if direct else [diff, covers.f]
    result = close([(degree, suc(h)), (P, K), (Q, K)], intros(hs, pair(frame, cap)) if direct else intros(hs, cap))
    if not direct:
        result = gen(col, pair(frame, result))
    return theorem(intro(LE(m, span), result))


if __name__ == '__main__':
    init_roots(sys.argv[1])
    W.finish(answer(True))

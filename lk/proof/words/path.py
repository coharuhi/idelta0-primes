"""Numerical certificates for tower sizes. A position i budgets i+1 records."""
from level import *
import level as L0


def load_path(path, src='level'):
    global h, B, U, m, K, C, Z, O, two, cap, full, wide, expand0, base, up_, cb, W0, N
    L0.setup_level(path, src)
    h, B, U, m, K, C, Z, O, two, cap = R0.h, R0.B, R0.U, R0.m, R0.K, R0.C, R0.Z, R0.O, R0.two, R0.cap
    full = L0.full
    wide = L0.wide
    if src == 'level':
        expand0, base, up_ = split(full, 3)
    cb = pa(15, C)
    for i in range(1, 5):
        cb = le_le(cb, D.factor(R0.pos, power(i)))
    cb = le_le(cb, R0.space)
    W0, N = vv(1610, 2)


def prior_level(w, i, s):
    j, r, c = vv(1600, 3)
    details = conj(LT(O, r), EQ(s, sq(r)), EQ(twice(c), r), LE(cost(suc(j)), i), T.read(w, j, r))
    return Bex(j, i, Bex(r, s, Bex(c, r, details)))


def level_at(w, i, s):
    return AND(T.read(w, i, s), OR(EQ(s, two), prior_level(w, i, s)))


def describes(n, w):
    i, s = V(1603), V(1604)
    return Ball(i, n, Bex(s, C, level_at(w, i, s)))


def reaches(s, b):
    n, w, i = vv(1605, 3)
    return AND(LT(s, C), Bex(n, suc(b), Bex(w, K, AND(describes(n, w), Bex(i, n, T.read(w, i, s))))))


def marked(s):
    return reaches(s, h)


def rulebody(s):
    q, c = V(740), V(741)
    base = AND(EQ(s, two), table0())
    step = Bex(q, s, Bex(c, q, conj(EQ(s, sq(q)), marked(q), EQ(twice(c), q), local_pair(q, c))))
    return OR(base, step)


def rule(s):
    return IF(marked(s), rulebody(s))


def path(t):
    return Ball(V(761), t, rule(V(761)))


def report(s, i):
    return conj(rulebody(s), functional(s), tight(s, suc(i)))


def present(s, b, sc, n, ln, w, lw, plan, i, li, rd):
    choice = give(Bex(V(1607), n, T.read(w, V(1607), s)), i, li, rd)
    return pair(sc, intro_exists(-W.expr[-reaches(s, b)][2], [(n, ln), (w, lw)], pair(plan, choice)))


def read_level(w, n, lw, ln, plan, i, li, s, sc, digit):
    u = V(1612)

    def got(lu, data):
        old, kind = split(data)
        ih = lt_le(li, le_cap(n, ln))
        same = T.same(w, lw, i, ih, u, lt_le(lu, cb), s, lt_le(sc, cb), old, digit)
        return rw(same, lambda t: OR(EQ(t, two), prior_level(w, i, t)), kind)
    return get(inst(plan, i, li), u, got)


def chart():
    w, n = W0, N
    t, i, s = vv(1613, 3)
    plan = hyp(describes(n, w))
    ln, lw = hyp(LT(n, cap)), hyp(LT(w, K))

    def property_(i):
        return IF(LT(i, n), Ball(s, C, IF(T.read(w, i, s), report(s, i))))

    def claim(t):
        return Ball(i, t, property_(i))
    start = close([(i, Z)], [], absurd(hyp(LT(i, Z)), pa(5, i), property_(i)))
    tn = hyp(LT(t, n))
    sc = hyp(LT(s, C))
    ts = hyp(T.read(w, t, s))
    info = read_level(w, n, lw, ln, plan, t, tn, s, sc, ts)

    def start_(e):
        table, det, limit = split(base, 3)
        limit = tightup(two, O, suc(t), use(pa(7, suc(t)), at(D.zgt, t)), limit, expand0)
        facts = rw(flip(e), lambda y: AND(functional(y), tight(y, suc(t))), pair(det, limit))
        flag = choose_or(list(W.expr[rulebody(s)][1:]), 0, pair(e, table))
        return pair(flag, facts)
    j, r, c = vv(1620, 3)

    def advance(lj, lr, lc, data):
        big, same, half, cost_, rd = split(data, 5)
        rc = lt_trans(lr, sc)
        jn = lt_trans(lj, tn)
        parent = present(r, h, rc, n, ln, w, lw, plan, j, jn, rd)
        result = use(inst(use(inst(hyp(claim(t)), j, lj), jn), r, rc), rd)
        _, det, limit = split(result, 3)
        th = lt_le(tn, le_cap(n, ln))
        bounds = lt_trans(add_lt(lj, O), add_lt(th, O))
        up = apply(many(up_, (r, rc), (c, lc), (suc(j), bounds)), big, L(same, sc), half,
                  le_lt(cost_, th), det, limit)
        new, det_, tight_ = split(up, 3)
        raised = tightup(sq(r), up_b(j), suc(t), D.add_r(cost_, O), tight_, expand0)
        facts = rw(flip(same), lambda y: AND(functional(y), tight(y, suc(t))), pair(det_, raised))
        fs = list(W.expr[rulebody(s)][1:])
        exists = intro_exists(fs[1], [(r, lr), (c, lc)], pack(same, parent, half, new))
        return pair(choose_or(fs, 1, exists), facts)

    def up_b(j):
        return suc(cost(suc(j)))
    ans = either(info, lambda k, p: start_(p) if not k else wrap_ex(p, [j, r, c], advance))
    now = intro(tn.f, close([(s, C)], [ts.f], ans))
    old = inst(hyp(claim(t)), i, hyp(LT(i, t)))
    top = rw(flip(hyp(EQ(i, t))), property_, now)
    li = hyp(LT(i, suc(t)))
    step = intro_all([(i, suc(t))], cases(use(at(D.last, i, t), li), old, top))
    return close([(n, cap), (w, K)], [plan.f], at(induction(t, claim(t), start, step), n))


def path_all():
    verified = chart()
    q = V(761)
    marker = hyp(marked(q))
    sc, cert = split(marker)

    def found(ln, lw, body):
        plan, slot_ = split(body)
        valid = use(many(verified, (N, ln), (W0, lw)), plan)
        i = V(1619)

        def select(li, data):
            entry = use(inst(valid, i, li), li)
            return proj(use(inst(entry, q, sc), data), 0)
        return get(slot_, i, select)
    return gen(q, intro(marker.f, wrap_ex(cert, [N, W0], found)))


def prove():
    return finish_frame(path_all())


if __name__ == '__main__':
    load_path(sys.argv[1])
    W.finish(prove())

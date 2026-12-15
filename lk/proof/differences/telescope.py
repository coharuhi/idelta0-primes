"""The sum of signed differences telescopes with an error at most twice the sum of local errors."""
from prefix_table import *
from linearorder import pairlaw
import prefix_table as S


def setup(path):
    init(path)
    global n, c, j, x, v, w, i, t, Z, O, fr, h, B, U, m, args, room, cap, full, e, k, y, a, b, p, r, l, s, u, d
    n, c, j, x, v, w, i, t = vv(3400, 8)
    Z, O, fr, h, B, U, m, args, room = S.Z, S.O, S.fr, S.h, S.B, S.U, S.m, S.args, S.room
    cap, full = suc(c), suc(room)
    e, k, y, a, b, p, r, l, s, u, d = vv(3660, 11)


def f(j, x):
    return R(sums.address(40, [j]), x)


def g(j, x):
    return R(sums.address(41, [j]), x)


def controls():
    all0 = Ball(j, suc(n), Bex(x, cap, f(j, x)))
    unique = every([(j, suc(n)), (v, cap), (w, cap)], [f(j, v), f(j, w)], EQ(v, w))
    step = every([(k, n), (y, cap), (p, cap), (r, cap)], [f(suc(k), y), f(k, p), g(k, r)], pairlaw(y, p, r, e))
    return [all0, unique, *single(g), step]


def sides(t, a, b, p, r):
    # sum(P-Q) = 2(P(0)-P(t)) +/- 2 t e
    left = add(p, twice(b))
    right = add(r, twice(a))
    error = twice(mul(t, e))
    return [(left, add(right, error)), (right, add(left, error))]


def target(t, a, b, p, r):
    return conj(*[LE(x, y) for x, y in sides(t, a, b, p, r)])


def prove():
    total, one, other, both0, step = map(hyp, controls())
    lj = hyp(LT(j, n))
    ljn = lt_trans(lj, at(D.gt, n))
    short = intro_all([(j, n)], inst(total, j, ljn))
    unique = intro_all([(j, n)], inst(one, j, ljn))
    facts = [prefix(f, list(map(hyp, fr)), short, unique), prefix(g, list(map(hyp, fr)), other, both0)]

    def start(t):
        return [f(Z, a), f(t, b), scan(f, t, p), scan(g, t, r)]
    end = [(a, cap), (b, cap), (p, full), (r, full)]
    la, lb, lp, lr = [hyp(LT(i, b)) for i, b in end]

    def goal(t):
        return every(end, start(t), target(t, a, b, p, r))

    def inv(t):
        return IF(LE(t, n), goal(t))
    begin, now, first, second = map(hyp, start(Z))
    same = apply(many(one, (Z, at(D.zgt, n)), (a, la), (b, lb)), begin, now)
    p0 = use(inst(facts[0][2], p, lp), first)
    r0 = use(inst(facts[1][2], r, lr), second)
    raw = pair(*[same_le(P.identity_eq(x, y)) for x, y in sides(Z, a, a, Z, Z)])
    raw = rw(same, lambda t: target(Z, a, t, Z, Z), raw)
    raw = rw(flip(p0), lambda t: target(Z, a, b, t, Z), raw)
    raw = rw(flip(r0), lambda t: target(Z, a, b, p, t), raw)
    base = intro(LE(Z, n), intro_all(end, intros(start(Z), raw)))
    large = hyp(LE(suc(k), n))
    lk = lt_le(at(D.gt, k), large)
    prev = use(hyp(inv(k)), weak_lt(lk))
    begin, now, first, second = map(hyp, start(suc(k)))

    def advance(ll, ls, lu, ld, old1, old2, here1, here2):
        law = apply(many(prev, (a, la), (u, lu), (l, ll), (s, ls)), begin, here1, old1, old2)
        branch = apply(many(step, (k, lk), (b, lb), (u, lu), (d, ld)), now, here1, here2)

        def charge(reverse):
            idx = int(reverse)
            full = P.plus(proj(law, idx), proj(branch, idx))
            lp0, rp0 = sides(suc(k), a, b, add(l, u), add(s, d))[idx]
            return P.cancel(full, lp0, rp0, u)
        # Both signed directions use the same summation equations.
        result = pair(charge(False), charge(True))
        eq0 = apply(many(facts[0][3], (k, lk), (p, lp), (l, ll), (u, lu)), first, old1, here1)
        eq1 = apply(many(facts[1][3], (k, lk), (r, lr), (s, ls), (d, ld)), second, old2, here2)
        out = rw(flip(eq0), lambda t: target(suc(k), a, b, t, add(s, d)), result)
        return rw(flip(eq1), lambda t: target(suc(k), a, b, p, t), out)
    records = [(l, at(facts[0][0], k)), (s, at(facts[1][0], k)), (u, inst(short, k, lk)), (d, inst(other, k, lk))]

    def walk(i, lts, vals):
        if i == 4:
            return advance(*lts, *vals)
        t, pr = records[i]
        return get(pr, t, lambda lt, val: walk(i + 1, lts + [lt], vals + [val]))
    next0 = intro(large.f, intro_all(end, intros(start(suc(k)), walk(0, [], []))))
    result = induction(k, inv(k), base, next0)
    return gens([*args, e], intros([*fr, *controls()], pack(pack(*facts[0]), pack(*facts[1]), result)))


if __name__ == '__main__':
    setup(sys.argv[1])
    W.finish(prove())

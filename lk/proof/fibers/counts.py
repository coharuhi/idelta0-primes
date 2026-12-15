"""Count a short bounded predicate, compare a set with a union, and bound a sub-singleton."""
import prefix_table as S
from prefix_table import *
from halves import either
from large_normal import setup_normal
import emit_lk


def init0(path):
    sys.setrecursionlimit(30000)
    S.init(path)
    global Z, O, H0, B0, U0, m0, frm, high, guards, derive, adjust
    Z, O = W.Z, W.O
    H0, B0, U0, m0 = frm = vv(1200, 4)
    high = H0
    for _ in range(17):
        high = mul(high, high)
    guards = [*S.fr[:6], LT(mul(high, O), B0)]
    _, adjust, derive = setup_normal()


def digit(f, i, v):
    return AND(IF(f(i), EQ(v, O)), IF(-f(i), EQ(v, Z)))


def scan0(n, f, r, v):
    i, z = vv(3406, 2)
    entry = AND(IF(LT(i, n), AND(LT(z, suc(O)), digit(f, i, z))), IF(LE(n, i), EQ(z, Z)))
    return W.syntax('S', *frm, n, r, v, i, z, entry)


def make0(f, i, truth):
    one = truth.f == f(i)
    v = O if one else Z
    yes = refl(v) if one else absurd(hyp(f(i)), truth, EQ(v, O))
    no = absurd(truth, hyp(-f(i)), EQ(v, Z)) if one else refl(v)
    return pair(intro(f(i), yes), intro(-f(i), no))


def prefix0(n, f):
    S.q, S.c, S.room = n, O, mul(n, O)
    j, x, v, w = vv(3402, 4)

    def weight(i, x):
        return digit(f, i, x)

    def accept(h):
        true = h.f == f(j)
        return give(Bex(x, suc(O), weight(j, x)), O if true else Z, at(D.gt if true else D.zgt, O), make0(f, j, h))
    supply = intro_all([(j, n)], by_cases(f(j), accept, accept))
    left, right = map(hyp, [weight(j, v), weight(j, w)])

    def unique(h):
        k = int(h.f != f(j))
        return trans(use(proj(left, k), h), flip(use(proj(right, k), h)))
    one = intro_all([(j, n), (v, suc(O)), (w, suc(O))], intros([left.f, right.f], by_cases(f(j), unique, unique)))
    return S.prefix(weight, list(map(hyp, [*guards, LE(n, high)])), supply, one)


def bound(n):
    return suc(mul(n, O))


class Count:
    def __init__(self, n, f):
        self.n, self.f, self.bound = n, f, bound(n)
        self.exists, self.single, self.zero, self.succ = prefix0(n, f)

    def val(self, t, v):
        return scan0(self.n, self.f, t, v)

    def unsigned(self, x):
        return hyp(LT(x, self.bound))

    def initial(self, x):
        return use(inst(self.zero, x, self.unsigned(x)), hyp(self.val(Z, x)))

    def step(self, j, lj, x, p, lp, flag):
        yes = flag.f == self.f(j)
        bit = O if yes else Z
        hit = many(self.succ, (j, lj), (x, self.unsigned(x)), (p, lp), (bit, at(D.gt if yes else D.zgt, O)))
        return apply(hit, hyp(self.val(suc(j), x)), hyp(self.val(j, p)), make0(self.f, j, flag))


def ps(f, x):
    return R(sums.address(140 + f, [x]), Z)


def zero(n, col, none):
    j, p, v = vv(481, 3)

    def inv(t):
        return IF(LE(t, n), every([(v, col.bound)], [col.val(t, v)], EQ(v, Z)))
    base = intro(LE(Z, n), intro_all([(v, col.bound)], intro(col.val(Z, v), col.initial(v))))
    more = hyp(LE(suc(j), n))
    lj = lt_le(at(D.gt, j), more)
    old = use(hyp(inv(j)), weak_lt(lj))

    def prev(lp, hit):
        eq = use(inst(old, p, lp), hit)
        step = col.step(j, lj, v, p, lp, inst(none, j, lj))
        return cut(hit, combine(step, pa(1, p), eq))
    proof = get(at(col.exists, j), p, prev)
    nxt = intro(more.f, intro_all([(v, col.bound)], intro(col.val(suc(j), v), proof)))
    return use(at(induction(j, inv(j), base, nxt), n), pa(15, n))


def at_most_one(n, col, unique):
    j, p, v, r = vv(481, 4)

    def empty(t):
        return Ball(r, t, -col.f(r))

    def inv(t):
        return IF(LE(t, n), every([(v, col.bound)], [col.val(t, v)], AND(LE(v, O), IF(empty(t), EQ(v, Z)))))
    init = col.initial(v)
    init = pair(left(flip(init), pa(5, O)), intro(empty(Z), init))
    base = intro(LE(Z, n), intro_all([(v, col.bound)], intro(col.val(Z, v), init)))
    more = hyp(LE(suc(j), n))
    lj = lt_le(at(D.gt, j), more)
    old = use(hyp(inv(j)), weak_lt(lj))

    def prev(lp, hit):
        prior, none = split(use(inst(old, p, lp), hit))

        def yes(flag):
            lr = hyp(LT(r, j))
            same = apply(many(unique, (r, lt_trans(lr, lj)), (j, lj)), hyp(col.f(r)), flag)
            no = prove_by_contra(col.f(r), L(same, lr), pa(15, j))
            eq = use(none, intro_all([(r, j)], no))
            step = col.step(j, lj, v, p, lp, flag)
            one = combine(step, lift(eq, suc), pa(3, Z, O), pa(1, O))
            bad = inst(hyp(empty(suc(j))), j, at(D.gt, j))
            return pair(same_le(one), intro(empty(suc(j)), absurd(flag, bad, EQ(v, Z))))

        def negative(flag):
            eq = trans(col.step(j, lj, v, p, lp, flag), pa(1, p))
            subs = intro_all([(r, j)], inst(hyp(empty(suc(j))), r, lt_trans(hyp(LT(r, j)), at(D.gt, j))))
            return pair(left(flip(eq), prior), intro(empty(suc(j)), trans(eq, use(none, subs))))
        return cut(hit, by_cases(col.f(j), yes, negative))
    proof = get(at(col.exists, j), p, prev)
    nxt = intro(more.f, intro_all([(v, col.bound)], intro(col.val(suc(j), v), proof)))
    end = use(at(induction(j, inv(j), base, nxt), n), pa(15, n))
    return intro_all([(v, col.bound)], intro(col.val(n, v), proj(use(inst(end, v, col.unsigned(v)), hyp(col.val(n, v))), 0)))


def sum_bound(n, cols, cover):
    j = V(480)
    size = len(cols)
    vs, prev = vv(490, size), vv(495, size)

    def chain0(xs):
        return xs[1] if size == 2 else add(xs[1], xs[2])

    def vals(t):
        return [col.val(t, v) for col, v in zip(cols, vs)]
    bs = [(v, bound(n)) for v in vs]

    def inv(t):
        return IF(LE(t, n), every(bs, vals(t), LE(vs[0], chain0(vs))))
    start = derive(vs[0], chain0(vs), same_le(cols[0].initial(vs[0])), *[pa(5, v) for v in vs[1:]])
    base = intro(LE(Z, n), intro_all(bs, intros(vals(Z), start)))
    more = hyp(LE(suc(j), n))
    lj = lt_le(at(D.gt, j), more)
    old = use(hyp(inv(j)), weak_lt(lj))
    point = inst(cover, j, lj)

    def calc(lts, hits):
        last = apply(many(old, *zip(prev, lts)), *hits)

        def select(flags):
            if len(flags) < size:
                def branch(p):
                    return select(flags + [p])
                return by_cases(cols[len(flags)].f(j), branch, branch)
            bits = [p.f == col.f(j) for col, p in zip(cols, flags)]
            if bits[0] and not any(bits[1:]):
                err = use(point, flags[0])
                no = flags[1] if size == 2 else pair(flags[1], flags[2])
                return absurd(err, no, LE(vs[0], chain0(vs)))
            eqs = [col.step(j, lj, v, p, l, g) for col, v, p, l, g in zip(cols, vs, prev, lts, flags)]
            extra = [pa(5, O)] * (sum(bits[1:]) - int(bits[0]))
            return derive(vs[0], chain0(vs), last, same_le(eqs[0]), *[same_le(flip(x)) for x in eqs[1:]], *extra)
        out = select([])
        for h in hits:
            out = cut(h, out)
        return out

    def load(i, lts, hits):
        if i == size:
            return calc(lts, hits)
        return get(at(cols[i].exists, j), prev[i], lambda l, h: load(i + 1, lts + [l], hits + [h]))
    step = intro(more.f, intro_all(bs, intros(vals(suc(j)), load(0, [], []))))
    return use(at(induction(j, inv(j), base, step), n), pa(15, n))


def prove():
    n, i, j = vv(470, 3)
    cols = [Count(n, lambda x, k=k: ps(k, x)) for k in range(3)]
    p = cols[0]
    no = Ball(i, n, -ps(0, i))
    unique = every([(i, n), (j, n)], [ps(0, i), ps(0, j)], EQ(i, j))
    sub = Ball(i, n, IF(ps(0, i), ps(1, i)))
    cover = Ball(i, n, IF(ps(0, i), OR(ps(1, i), ps(2, i))))
    laws = pack(at(p.exists, n), at(p.single, n), intro(no, zero(n, p, hyp(no))),
        intro(unique, at_most_one(n, p, hyp(unique))), intro(sub, sum_bound(n, cols[:2], hyp(sub))),
        intro(cover, sum_bound(n, cols, hyp(cover))))
    return gens([*frm, n], intros([*guards, LE(n, high)], laws))


if __name__ == '__main__':
    init0(sys.argv[1])
    emit_lk.finish(sys.argv[1], prove())

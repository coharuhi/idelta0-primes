"""Common writer rules for binary polynomials. Only the original core checks the output."""
from halves import *
import emit_lk
dy = Y.dy
eq = P.identity_eq


def start(path):
    init(path)
    Y.Z, Y.O, Y.two = W.Z, W.O, twice(W.O)
    Y.a, Y.c, Y.k, Y.l, Y.z, Y.q, Y.f = vv(240, 7)
    E0.Z, E0.O, E0.q = W.Z, W.O, Y.q
    E0.t, E0.u, E0.x, E0.y, E0.h, E0.s, E0.j, E0.lim = vv(270, 8)
    row.Z, row.O, row.half = W.Z, W.O, Y.dy_half()
    A.spacing = row.spacing()
    A.dbl = Y.dy_double()
    previous.cache_clear()


def main(fn):
    start(sys.argv[1])
    emit_lk.finish(sys.argv[1], fn())


@cache
def previous(name):
    return reuse.copy(name)


def law(p, *args):
    for arg in args:
        p = use(p, arg) if isinstance(arg, Fact) else at(p, arg)
    return p


def repeat(f, n):
    for _ in range(n):
        f = proj(f, 1)
    return f


def half_or_one(t, dt, u, one, twostep):
    def even(big):
        def found(_, e):
            du = use(at(row.half, u), rw(flip(e), dy, dt))
            return twostep(e, du)
        return get(Y.is_even(dt, big), u, found)
    return with_le(use(pa(7, t), proj(dt, 0)), even, one)


def strong(t, prop, step, i):
    """Bounded strong induction using the invariant 'for every t<i'."""

    def prior(i):
        return Ball(t, i, prop(t))
    base = intro_all([(t, W.Z)], absurd(hyp(LT(t, W.Z)), pa(5, t), prop(t)))
    ih = hyp(prior(i))
    earlier = inst(ih, t, hyp(LT(t, i)))
    e = hyp(EQ(t, i))
    now = step(lambda v, lt: inst(ih, v, H(e, lt)))
    assert now.f == prop(t)
    advance = cases(use(at(D.last, t, i), hyp(LT(t, suc(i)))), earlier, now)
    proved = induction(i, prior(i), base, intro_all([(t, suc(i))], advance))
    v = V(2709)
    result = gen(v, inst(at(proved, suc(v)), v, at(D.gt, v)))
    return gen(t, at(result, t))


def dyadic(t, prop, base, advance, offset=2700):
    """Prove prop for every dyadic by proving its instances at 1 and at 2u."""
    i, u = vv(offset, 2)

    def step(ih):
        dt = hyp(dy(t))

        def one(e):
            return rw(e, prop, base)

        def two(e, du):
            lt = H(e, add_pos_left(u, proj(du, 0)))
            earlier = use(ih(u, lt), du)
            return rw(e, prop, advance(u, du, earlier))
        return intro(dt.f, half_or_one(t, dt, u, one, two))
    return strong(t, lambda a: IF(dy(a), prop(a)), step, i)


def dbl(t, dt):
    return law(A.dbl, t, dt)


def spacing(a, b, da, db, s):
    return law(A.spacing, a, b, da, db, s)


def join(*ps):
    g = ps[0]
    for r in ps[1:]:
        g = combine_iff(g, r)
    return g


def same_bit(p):
    return equiv(p, p, hyp(p), hyp(p))


def endpoints(p):
    _, u, v = W.expr[-p.f]
    return W.expr[-u][2], W.expr[-v][2]


def xor_lift(p, q):
    b, a = endpoints(p)
    d, c = endpoints(q)
    return boole(iff(xor(a, c), xor(b, d)), [a, b, c, d], p, q)


def blank(i, x, di, small):
    return proj(law(previous('bitappend'), i, x, di, small), 0)


def positive_digit(i, x, di, yes):
    return prove_by_contra(LT(x, i), yes, blank(i, x, di, hyp(LT(x, i))))


def max0(t):
    return at(D.gt, t)


def under(p):
    return D.bounded_succ(p)


def last_le(p):
    a, b = D.data(p)
    return D.from_succ(a, W.expr[b][1], p)


def excludes(p, f):
    return prove_by_contra(f, p, hyp(-p.f))


def make(x, odd):
    return suc(twice(x)) if odd else twice(x)


def binary_cases(x, u, branch):
    """Open the two possible low digits of an arbitrary integer."""
    r = V(2708)
    two = twice(W.O)

    def split0(lu, lr, e):
        def option(odd, er):
            b = W.O if odd else W.Z
            red = combine(e, lift(flip(er), lambda v: add(mul(two, u), v)),
                        eq(add(mul(two, u), b), make(u, odd)))
            return branch(odd, red)

        def ifpos(pr):
            s = D.anti(use(pa(7, r), pr), D.from_succ(r, W.O, lr))
            return option(True, s)
        return caseZero(r, lambda er: option(False, er), ifpos)
    return wrap_ex(law(D.div, two, twice_pos(pa(6)), x), [u, r], split0)


def upper(n):
    return twice(suc(n))


def graphbits(pred, b, z):
    i = V(2611)
    return AND(LT(z, upper(b)), Ball(i, upper(b), IF(dy(i), iff(bit(i, z), pred(i)))))


def powerabove(b, n, fn):
    return get(at(proj(previous('ceiling'), 0), b), n, lambda ln, p: fn(ln, *split(p)))


def lowbit(x, odd):
    return proj(proj(at(previous('bitshift'), x), int(odd)), 0)


def highbit(x, odd, i, di):
    return law(proj(proj(at(previous('bitshift'), x), int(odd)), 1), i, di)


def scan(test, t, w):
    i = V(2630)
    return AND(iff(bit(W.O, w), test(W.O)),
          Ball(i, t, IF(dy(i), iff(bit(twice(i), w), xor(bit(i, w), test(twice(i)))))))


def parity_at(test, t):
    v = V(2631)
    return Bex(v, twice(t), AND(scan(test, t, v), bit(t, v)))


def restrict_trace(p, t, u, le):
    j = V(2630)
    return pair(proj(p, 0), intro_all([(j, t)], inst(proj(p, 1), j, lt_le(hyp(LT(j, t)), le))))


def prevstep(p, t, dt):
    return law(proj(p, 1), t, add_pos_left(t, proj(dt, 0)), dt)


def cell(x, y, t, i):
    j = V(2640)
    return Bex(j, suc(t), conj(EQ(mul(i, j), t), bit(i, x), bit(j, y)))


def coeff(x, y, t):
    return parity_at(lambda i: cell(x, y, t, i), t)


def polyadd(x, y, z):
    return graphbits(lambda i: xor(bit(i, x), bit(i, y)), add(x, y), z)


def polymul(x, y, z):
    return graphbits(lambda i: coeff(x, y, i), mul(x, y), z)


def instpred(name, pred):
    return expand.copy(name, lambda i, b: pred(i) if b == W.Z else R(i, b))


def cancel_product(pos, e):
    return D.anti(cancel_times(pos, same_le(e)), cancel_times(pos, same_le(flip(e))))


def deduce_iff(left0, right0, forward, back):
    return equiv(left0, right0, forward(hyp(left0)), back(hyp(right0)))


def map_scan(old, new, t, change):
    """Transfer a prefix parity along pointwise agreement, preserving its actual trace."""
    i, v = V(2630), V(2658)

    def side(a, b, rev, p):
        def read(j, dj, le):
            h = change(j, dj, le)
            return reflect(h) if rev else h

        def given(lv, h):
            tr, bit0 = split(h)
            head = join(proj(tr, 0), read(W.O, Y.dy_one(), use(pa(7, t), proj(hyp(dy(t)), 0))))
            li, di = hyp(LT(i, t)), hyp(dy(i))
            twice_ok = spacing(i, t, di, hyp(dy(t)), li)
            current = law(proj(tr, 1), i, li, di)
            step = join(current, xor_lift(same_bit(bit(i, v)), read(twice(i), dbl(i, di), twice_ok)))
            rule = intro_all([(i, t)], intro(di.f, step))
            return give(parity_at(b, t), v, lv, pack(pair(head, rule), bit0))
        return get(p, v, given)
    return deduce_iff(parity_at(old, t), parity_at(new, t), lambda p: side(old, new, False, p), lambda p: side(new, old, True, p))


def op(graph0, x, y):
    return split(proj(at(graph0, x, y), 0), 3), split(proj(at(graph0, x, y), 1), 3)


def extensional(x, y, match):
    i = V(2615)
    di = hyp(dy(i))
    all_ = intro_all([(i, upper(add(x, y)))], intro(di.f, match(i, di)))
    return law(proj(previous('ceiling'), 1), x, y, all_)


def by_bits(x, y, low, high):
    def compare(i, di):
        k = V(2689)

        def one(e):
            return rw(e, lambda a: iff(bit(a, x), bit(a, y)), low)

        def more(e, dk):
            return rw(e, lambda a: iff(bit(a, x), bit(a, y)), high(k, dk))
        return half_or_one(i, di, k, one, more)
    return extensional(x, y, compare)

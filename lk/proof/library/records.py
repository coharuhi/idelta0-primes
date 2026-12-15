"""One arithmetic digit records the operation, field size and three words."""
from words import *
import words as T
import field as F
import inst as change


def begin(path):
    global h, B, U, m, K, C, Z, O, two, cap, pos, large, space, small, frame, s0, s1, top
    T.start(path)
    h, B, U, m, K, C, Z, O, two, cap = T.Ht, T.B, T.U, T.m, T.K, T.C, T.Z, T.O, T.two, T.cap
    s0, s1 = vv(1240, 2)
    small = hyp(LT(two, C))
    space = hyp(LE(power(5), B))
    large = lt_trans(at(D.gt, O), small)
    pos = lt_trans(pa(6), large)
    top = hyp(LT(Z, h))
    frame = T.frame + [small.f, space.f, top.f]


def finish_frame(p):
    return gens([h, B, U, m, C], intros(frame, p))


def loadproof(n):
    return apply(at(reuse.copy(n), h, B, U, m, C), *map(hyp, frame))


def power(n):
    p = C
    for _ in range(n - 1):
        p = mul(C, p)
    return p


def tag(k):
    return Z if k == '+' else O


def digit(v, x):
    return add(mul(C, v), x)


def code(s, k, x, y, z):
    return digit(digit(digit(digit(s, z), y), x), tag(k))


def sq(q):
    return mul(q, q)


def basewords():
    return [(k, x, y, F.bit(k, x, y)) for k in '+*' for x in [Z, O] for y in [Z, O]]


def extend(q, c, k, vs):
    a, b, u, v = vs[:4]
    # Operation order is also the witness order in the checked field rules.
    steps, out = F.flatten(*F.liftop(c, k, (a, b), (u, v)))
    env = {t: w for (*_, t), w in zip(steps, vs[4:])}

    def at_(x):
        return env.get(x, x)
    deps = [(q, o, at_(x), at_(y), at_(w)) for o, x, y, w in steps]
    output = (sq(q), k, F.word(q, a, b), F.word(q, u, v), F.word(q, *map(at_, out)))
    return output, deps


def arity(k):
    return 2 if k == '+' else 8


def vars_(k, first=1260):
    return vv(first, 4 + arity(k))


def bigor(fs):
    a = fs[-1]
    for b in reversed(fs[:-1]):
        a = OR(b, a)
    return a


def choose_or(fs, i, p):
    if i == 0:
        assert p.f == fs[0]
        if len(fs) == 1:
            return p
        f = bigor(fs[1:])
        return Fact(OR(p.f, f), p.ctx, line('or', line('w', p.n, f), p.f, f))
    q = choose_or(fs[1:], i - 1, p)
    return Fact(OR(fs[0], q.f), q.ctx, line('or', line('w', q.n, fs[0]), fs[0], q.f))


def either(p, fn, i=0, n=2):
    if i == n - 1:
        return fn(i, p)
    _, l, r = W.expr[p.f]
    return cases(p, fn(i, hyp(l)), either(hyp(r), fn, i + 1, n))


def bounded(q, vs, f):
    for x in reversed(vs):
        f = Bex(x, q, f)
    return f


def bottom(v):
    return [EQ(v, code(two, *r)) for r in basewords()]


def branch(v, test, r, c, k):
    vs = vars_(k)
    out, deps = extend(r, c, k, vs)
    return bounded(r, vs, conj(EQ(v, code(*out)), *(test(code(*d)) for d in deps)))


def rise(v, test):
    r, c = V(1250), V(1251)
    return Bex(r, C, Bex(c, r, conj(LT(O, r), EQ(twice(c), r), LT(sq(r), C),
                                   OR(*[branch(v, test, r, c, k) for k in '+*']))))


def reason(v, test):
    return OR(bigor(bottom(v)), rise(v, test))


def has(n, w, v):
    i = V(1275)
    return AND(LT(v, B), Bex(i, n, T.read(w, i, v)))


def hits(n, w):
    return lambda v: has(n, w, v)


def row(n, w, i):
    v = V(1276)
    return Bex(v, B, AND(T.read(w, i, v), reason(v, hits(n, w))))


def valid(n, w):
    i = V(1277)
    return Ball(i, n, row(n, w, i))


def certified(v, L):
    n, w = V(1278), V(1279)
    return Bex(n, suc(L), Bex(w, K, AND(valid(n, w), has(n, w, v))))


def op(s, k, x, y, z):
    return certified(code(s, k, x, y, z), h)


def transfer(v, test, target, tr, pr):
    # Positive occurrence of every required subclaim.
    r, c = vv(1280, 2)
    dest = reason(v, target)

    def lifted(lr, lc, info):
        big, half, lt, steps = split(info, 4)

        def arm(idx, p):
            k = '+*'[idx]
            vs = vars_(k, 1282)
            out, deps = extend(r, c, k, vs)

            def got(*ps):
                *ls, body = ps
                eq, *claims = split(body, 1 + len(deps))
                facts = [tr(code(*d), hf) for d, hf in zip(deps, claims)]
                return intro_exists(branch(v, target, r, c, k), list(zip(vs, ls)), pack(eq, *facts))
            return choose_or([branch(v, target, r, c, j) for j in '+*'], idx, wrap_ex(p, vs, got))
        return intro_exists(rise(v, target), [(r, lr), (c, lc)], pack(big, half, lt, either(steps, arm)))
    return either(pr, lambda i, g: choose_or([bigor(bottom(v)), rise(v, target)], i,
        g if not i else wrap_ex(g, [r, c], lifted)))


def occurred(n, w, v, lv, i, li, rd):
    return pair(lv, give(Bex(V(1275), n, T.read(w, V(1275), v)), i, li, rd))


def proof(v, L, n, ln, w, lw, good, member):
    return intro_exists(certified(v, L), [(n, ln), (w, lw)], pair(good, member))


def enclose(p, n, w, fn):
    return wrap_ex(p, [n, w], lambda ln, lw, body: fn(ln, lw, *split(body)))


def opened():
    v, n, w, i, d = vv(1300, 5)
    goal = reason(v, lambda x: certified(x, h))
    source = hyp(certified(v, h))

    def found(ln, lw, ok, mem):
        lv, addr = split(mem)

        def where(li, data):
            def entry(ld, body):
                digit, why = split(body)
                eq = T.same(w, lw, i, lt_le(li, le_cap(n, ln)), d, ld, v, lv, digit, data)
                part = rw(eq, lambda x: reason(x, hits(n, w)), why)
                return transfer(v, hits(n, w), lambda x: certified(x, h),
                         lambda x, p: proof(x, h, n, ln, w, lw, ok, p), part)
            return get(inst(ok, i, li), d, entry)
        return get(addr, i, where)
    return gen(v, intro(source.f, enclose(source, n, w, found)))

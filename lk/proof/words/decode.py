"""Read a root of a certificate and expose its immediate smaller claims."""
from records import *
import records as R0
import construct as A0


def load_all(path, src='construct'):
    global h, B, U, m, K, C, Z, O, two, cap, full, positive, wide, expand0, opened0, seed0, builders
    A0.load(path, src)
    h, B, U, m, K, C, Z, O, two, cap = R0.h, R0.B, R0.U, R0.m, R0.K, R0.C, R0.Z, R0.O, R0.two, R0.cap
    full = A0.full
    positive, wide = A0.positive, A0.wide
    if src == 'construct':
        opened0, expand0, seed0, a, b = split(full, 5)
        builders = {'+': a, '*': b}


def cmp(q, p, x, y, a, b, la, lb, e):
    # q*x+a=q*y+b; a,b<q.
    l, r = ends(e)
    lo, hi = D.under(q, l, p, x, a, la, refl(l))
    lo2, hi2 = D.under(q, l, p, y, b, lb, e)
    high = D.compare(p, x, y, lo, hi, lo2, hi2)
    same = combine(e, lift(flip(high), lambda z: add(mul(q, z), b)))
    return high, cancel_left(same, a, b)


def decodeone(x, y, p, q, e):
    a, u = W.expr[x][1:]
    b, v = W.expr[y][1:]
    return cmp(C, positive, W.expr[a][2], W.expr[b][2], u, v, p, q, e)


def low(e, a, b):
    return decodeone(*ends(e), a, b, e)


def decompose(e, ls, rs):
    # order of the four digit proofs is tag, x, y, z
    out = []
    for a, b in zip(ls, rs):
        e, x = low(e, a, b)
        out.append(x)
    return [e, *out]


def sq_big(r, big):
    pr = lt_trans(pa(6), big)
    rr = L(pa(10, r), D.mul_l(pr, big))
    return rr, le_lt(D.discard(W.O, r, big), rr)


def base_rel(s, k, x, y, z):
    return AND(EQ(s, two), bigor([conj(EQ(x, a), EQ(y, b), EQ(z, d))
                                 for t, a, b, d in basewords() if t == k]))


def level_rel(s, k, x, y, z):
    r, c = V(1400), V(1401)
    vs = vars_(k, 1402)
    out, deps = extend(r, c, k, vs)
    body = conj(LT(O, r), EQ(s, sq(r)), EQ(twice(c), r), EQ(x, out[2]), EQ(y, out[3]), EQ(z, out[4]),
                  *(op(*d) for d in deps))
    return Bex(r, s, Bex(c, r, bounded(r, vs, body)))


def evidence(s, k, x, y, z):
    return OR(base_rel(s, k, x, y, z), level_rel(s, k, x, y, z))


def tag_bad(e, goal):
    return reject(L(e, pa(6)) if first(e) == Z else H(e, pa(6)), goal)


def prove_read(k):
    s, x, y, z = vv(1420, 4)
    conditions = [(s, C), (x, s), (y, s), (z, s)]
    pending = hyp(op(s, k, x, y, z))
    unpacked = use(at(opened0, code(s, k, x, y, z)), pending)
    left_, right_ = base_rel(s, k, x, y, z), level_rel(s, k, x, y, z)
    goal = OR(left_, right_)
    sc = hyp(LT(s, C))
    bounds = [wide[tag(k)]] + [lt_trans(hyp(LT(v, s)), sc) for v in (x, y, z)]

    def ground(j, e):
        t, a, b, d = basewords()[j]
        if t != k:
            return tag_bad(low(e, bounds[0], wide[tag(t)])[1], goal)
        same, _, xe, ye, ze = decompose(e, bounds, [wide[v] for v in [tag(t), a, b, d]])
        forms = [conj(EQ(x, f), EQ(y, g), EQ(z, h)) for op_, f, g, h in basewords() if op_ == k]
        top = pair(same, choose_or(forms, j % 4, pack(xe, ye, ze)))
        return choose_or([left_, right_], 0, top)
    r, c = V(1425), V(1426)

    def high(lr, lc, info):
        big, half, lt, steps = split(info, 4)
        pr = lt_trans(pa(6), big)

        def arm(idx, node):
            t = '+*'[idx]
            vs = vars_(t, 1430)
            out, deps = extend(r, c, t, vs)

            def process(*args):
                *ls, body = args
                eq, children = split(body)
                if t != k:
                    return tag_bad(low(eq, bounds[0], wide[tag(t)])[1], goal)
                env = dict(zip(vs, ls))

                def inside(term):
                    _, u, a = W.expr[term]
                    b = W.expr[u][2]
                    return lt_trans(A0.lt_pair(r, pr, env[a], env[b]), lt)
                same, _, xe, ye, ze = decompose(eq, bounds, [wide[tag(t)], *map(inside, out[2:])])
                small = H(flip(same), sq_big(r, big)[0])
                bundle = pack(big, same, half, xe, ye, ze, children)
                short = intro_exists(right_, [(r, small), (c, lc), *zip(vs, ls)], bundle)
                return choose_or([left_, right_], 1, short)
            return wrap_ex(node, vs, process)
        return either(steps, arm)
    res = either(unpacked, lambda i, part: either(part, ground, n=8) if not i else wrap_ex(part, [r, c], high))
    return close(conditions, [pending.f], res)


def prove():
    return finish_frame(pack(expand0, seed0, builders['+'], builders['*'], prove_read('+'), prove_read('*')))


if __name__ == '__main__':
    load_all(sys.argv[1])
    W.finish(prove())

"""One checked prefix-sum interface for short finite arrays of bounded naturals."""
from linearorder import *
import linearorder as LO, schema


def init(path):
    start(path)
    global q, c, j, x, v, w, i, t, Z, O, fr, h, B, U, m, args, room
    q, c, j, x, v, w, i, t = vv(3400, 8)
    Z, O = W.Z, W.O
    h, B, U, m = A.pars
    high = h
    for _ in range(17):
        high = mul(high, high)
    fr = [*T.frame, LT(O, B), LT(Z, h), LT(mul(high, c), B), LE(q, high)]
    args = [h, B, U, m, q, c]
    room = mul(q, c)


def single(f):
    return [Ball(j, q, Bex(x, suc(c), f(j, x))),
            every([(j, q), (v, suc(c)), (w, suc(c))], [f(j, v), f(j, w)], EQ(v, w))]


def weight(f):
    return AND(IF(LT(i, q), AND(LT(t, suc(c)), f(i, t))), IF(-LT(i, q), EQ(t, Z)))


def scan(f, s, a):
    return W.syntax('S', h, B, U, m, q, s, a, i, t, weight(f))


def array(index, coords):
    return lambda j, x: R(sums.address(index, [*coords, j]), x)


def summary(f):
    def g(s, a):
        return scan(f, s, a)
    bound = suc(room)
    return [W.A(j, Bex(x, bound, g(j, x))),
        W.A(j, every([(v, bound), (w, bound)], [g(j, v), g(j, w)], EQ(v, w))),
        every([(v, bound)], [g(Z, v)], EQ(v, Z)),
        every([(j, q), (v, bound), (w, bound), (x, suc(c))],
              [g(suc(j), v), g(j, w), f(j, x)], EQ(v, add(w, x)))]


def prefix(f, guards, exists, one):
    *low, ph, large, small = guards
    params = [h, B, U, m, q, c, i, t, weight(f)]
    contract = fact(schema.rule(W.syntax, W.sub, *params), W.line('sum', *params))
    for _ in range(17):
        # The proof of positivity must reach the same squared height used for the sum.
        ph = L(pa(9, D.data(ph)[1]), D.mul_l(ph, ph))
    cb = le_lt(D.factor(ph, c), large)
    rb = le_lt(P.scale(c, small), L(pa(12, D.data(small)[0], c), large))
    rb = L(pa(12, c, q), rb)

    def entry(a, b):
        return W.sub(W.sub(weight(f), i, a), t, b)

    def to_B(a, b, proof, cap):
        return le_lt(D.from_succ(a, b, proof), cap)

    def chosen(lj, lx, raw):
        return pair(intro(lj.f, pair(lx, raw)), intro(-lj.f, absurd(lj, hyp(-lj.f), EQ(x, Z))))

    def exists0(lj):
        def accept(lx, data):
            return give(Bex(x, B, entry(j, x)), x, to_B(x, c, lx, cb), chosen(lj, lx, data))
        return get(inst(exists, j, lj), x, accept)

    def otherwise(out):
        lj = hyp(-out.f)
        witness = pair(intro(lj.f, absurd(lj, out, AND(LT(Z, suc(c)), f(j, Z)))), intro(out.f, refl(Z)))
        return give(Bex(x, B, entry(j, x)), Z, lt_trans(pa(6), low[-1]), witness)
    total = gen(j, by_cases(LT(j, q), exists0, otherwise))

    def item(a, lj):
        return split(use(proj(hyp(entry(j, a)), 0), lj))

    def outside(a, lj):
        return use(proj(hyp(entry(j, a)), 1), lj)

    def cap(lj):
        return D.from_succ(v, c, item(v, lj)[0])

    def null(lj):
        return left(flip(outside(v, lj)), pa(5, c))
    bounded = gen(j, intro_all([(v, B)], intro(entry(j, v), by_cases(LT(j, q), cap, null))))

    def equal(lj):
        lv, p = item(v, lj)
        lw, r = item(w, lj)
        return apply(many(one, (j, lj), (v, lv), (w, lw)), p, r)

    def bothzero(lj):
        return trans(outside(v, lj), flip(outside(w, lj)))
    unique = gen(j, intro_all([(v, B), (w, B)], intros([entry(j, v), entry(j, w)], by_cases(LT(j, q), equal, bothzero))))
    s, a, y, z = vv(3906, 4)
    total = gen(s, get(at(total, s), a, lambda la, p: give(Bex(a, B, entry(s, a)), a, la, p)))
    bounded = gen(s, intro_all([(y, B)], inst(at(bounded, s), y, hyp(LT(y, B)))))
    unique = gen(s, intro_all([(y, B), (z, B)], many(at(unique, s), (y, hyp(LT(y, B))), (z, hyp(LT(z, B))))))
    rule = apply(contract, *low, total, bounded, unique, *guards[-3:])
    available, bound, unique, initial, step = split(rule, 5)
    b = suc(room)

    def at0(lx, g):
        value = use(inst(at(bound, j), x, lx), g)
        return give(Bex(x, b, scan(f, j, x)), x, le_lt(value, at(D.gt, room)), g)
    obtain = gen(j, get(at(available, j), x, at0))

    def big(y):
        return to_B(y, room, hyp(LT(y, b)), rb)

    def val(k, y):
        return hyp(scan(f, k, y))

    def read(pr, k, y):
        return use(inst(pr, y, big(y)), val(k, y))
    same = apply(many(at(unique, j), (v, big(v)), (w, big(w))), val(j, v), val(j, w))
    unq = gen(j, intro_all([(v, b), (w, b)], intros([val(j, v).f, val(j, w).f], same)))
    first = intro_all([(v, b)], intro(val(Z, v).f, read(initial, Z, v)))
    next0 = read(read(inst(step, j, hyp(LT(j, q))), suc(j), v), j, w)
    fx = hyp(f(j, x))
    lx = hyp(LT(x, suc(c)))
    last = use(inst(next0, x, to_B(x, c, lx, cb)), chosen(hyp(LT(j, q)), lx, fx))
    final = intro_all([(j, q), (v, b), (w, b), (x, suc(c))], intros([val(suc(j), v).f, val(j, w).f, fx.f], last))
    result = [obtain, unq, first, final]
    assert [g.f for g in result] == summary(f)
    return result


def prove():
    f = array(25, [])
    hs = fr + single(f)
    return gens(args, intros(hs, pack(*prefix(f, list(map(hyp, fr)), *map(hyp, single(f))))))


if __name__ == '__main__':
    init(sys.argv[1])
    W.finish(prove())

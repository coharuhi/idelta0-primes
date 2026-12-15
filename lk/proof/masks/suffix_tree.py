"""Normalizing a tree to a suffix tree, preserving its leaves, root and exact local error."""
from reset import *
from togglepath import symmetric, fresh
from linearorder import pairlaw


def begin(path):
    setup(path)
    global n, u, k, y, d, z, l, r, m, w, i, j, t, h, p, q, a, b, Z, O, cap, fee, root, s, v, node
    n, u, k, y, d, z, l, r, m, w, i, j, t, h, p, q, a, b = vv(3620, 18)
    cap, fee, root, s, v, node = vv(3641, 6)
    Z, O = W.Z, W.O


def entry(k, y, a):
    return R(sums.address(23, [k, y]), a)


def normalized(k, y, a):
    h = V(3647)
    return Bex(h, u, AND(clean(k, y, h), entry(k, h, a)))


def rules(f):
    all_ = Ball(k, suc(n), Ball(y, u, Bex(a, cap, f(k, y, a))))
    one = every([(k, suc(n)), (y, u), (a, cap), (b, cap)], [f(k, y, a), f(k, y, b)], EQ(a, b))
    step = every([(k, n), (d, u), (y, u), (z, u), (p, cap), (a, cap), (b, cap)],
        [loc(k, d), change(u, d, y, z), f(suc(k), y, p), f(k, y, a), f(k, z, b)], pairlaw(p, a, b, fee))
    constant = every([(y, u), (a, cap)], [f(n, y, a)], EQ(a, root))
    return [all_, one, step, constant]


def prove():
    dy0 = hyp(Y.dy(u))
    total, unique, initial, branch, hidden = split(apply(at(reuse.copy('reset'), n, u), dy0, *map(hyp, layout(n, u))), 5)
    available, single, step, same = map(hyp, rules(entry))
    ly, lz, ld, lk, la, lb, lp, lv = map(hyp, [LT(y, u), LT(z, u), LT(d, u), LT(k, suc(n)), LT(a, cap), LT(b, cap), LT(p, cap), LT(v, cap)])

    def build(lw, hit):
        def done(la, raw):
            proof = give(normalized(k, y, a), w, lw, pair(hit, raw))
            return give(Bex(a, cap, normalized(k, y, a)), a, la, proof)
        return get(many(available, (k, lk), (w, lw)), a, done)
    all_ = intro_all([(k, suc(n)), (y, u)], get(at(total, k, y), w, build))

    def agree(lw, left0, ll, right0):
        eq = apply(many(at(unique, k, y), (w, lw), (l, ll)), proj(left0, 0), proj(right0, 0))
        data = rw(flip(eq), lambda q: entry(k, q, b), proj(right0, 1))
        return apply(many(single, (k, lk), (w, lw), (a, la), (b, lb)), proj(left0, 1), data)

    def both(x, y, fn):
        return get(hyp(x), w, lambda lw, left0: get(hyp(y), l, lambda ll, right0: fn(lw, left0, ll, right0)))

    def equality(t, z):
        return [normalized(t, y, a), normalized(t, z, b)]
    pair0 = equality(k, y)
    one = intro_all([(k, suc(n)), (y, u), (a, cap), (b, cap)], intros(pair0, both(*pair0, agree)))

    def root0(lw, raw):
        return use(many(same, (w, lw), (a, la)), proj(raw, 1))
    value = normalized(n, y, a)
    top = intro_all([(y, u), (a, cap)], intro(value, get(hyp(value), w, root0)))

    def leaf0(lw, raw):
        eq = apply(many(at(unique, Z, y), (w, lw), (y, ly)), proj(raw, 0), at(initial, y))
        return rw(eq, lambda s: entry(Z, s, a), proj(raw, 1))
    first = normalized(Z, y, a)
    direct = get(hyp(first), w, leaf0)
    other = give(first, y, ly, pair(at(initial, y), hyp(entry(Z, y, a))))
    leaf = intro_all([(y, u), (a, cap)], equiv(first, entry(Z, y, a), direct, other))
    lk0 = hyp(LT(k, n))
    slot = hyp(loc(k, d))
    flip0 = hyp(change(u, d, y, z))
    after = hyp(LT(k, i))
    current = hyp(LT(i, suc(n)))

    def lower(lw, left0, ll, right0):
        test = many(at(hidden, i), (k, lk0), (d, ld), (y, ly), (z, lz), (w, lw), (l, ll))
        eq = apply(test, after, slot, flip0, proj(left0, 0), proj(right0, 0))
        old = rw(flip(eq), lambda q: entry(i, q, b), proj(right0, 1))
        return apply(many(single, (i, current), (w, lw), (a, la), (b, lb)), proj(left0, 1), old)
    pair1 = equality(i, z)
    fixed = intro_all([(i, suc(n)), (k, n), (d, u), (y, u), (z, u), (a, cap), (b, cap)],
                    intros([after.f, slot.f, flip0.f, *pair1], both(*pair1, lower)))
    limit = [(k, lk0), (d, ld), (y, ly), (z, lz)]

    def switch(lw, prw, ll, prl, lr, prr):
        rule = many(branch, *limit, (w, lw), (l, ll), (r, lr))
        cases0, moved = split(apply(rule, slot, flip0, proj(prw, 0), proj(prl, 0), proj(prr, 0)))

        def move(reverse):
            left0, right0, point0, point1, v0, v1, bit0, bit1 = ((r, lr), (l, ll), (b, lb), (a, la), prr, prl, b, a) if reverse else ((l, ll), (r, lr), (a, la), (b, lb), prl, prr, a, b)
            at0 = hyp(EQ(w, left0[0]))
            parent = rw(at0, lambda q: entry(suc(k), q, p), proj(prw, 1))
            proof = many(fresh(many(step, (k, lk0), (d, ld), left0, right0, (p, lp)), cap), point0, point1)
            change0 = symmetric(u, d, l, r, moved) if reverse else moved
            out = apply(proof, slot, change0, parent, proj(v0, 1), proj(v1, 1))
            if not reverse:
                return out
            return rw(pa(3, b, a), lambda s: AND(LE(twice(p), add(s, twice(fee))), LE(s, add(twice(p), twice(fee)))), out)
        return cases(cases0, move(False), move(True))
    points = [normalized(suc(k), y, p), normalized(k, y, a), normalized(k, z, b)]

    def now(lw, prw, ll, prl):
        return get(hyp(points[2]), r, lambda lr, prr: switch(lw, prw, ll, prl, lr, prr))
    change0 = intro_all([(k, n), (d, u), (y, u), (z, u), (p, cap), (a, cap), (b, cap)],
                      intros([slot.f, flip0.f, *points], both(*points[:2], now)))
    post = [all_, one, change0, top]
    assert [row.f for row in post] == rules(normalized)
    return gens([n, u, cap, fee, root], intros([dy0.f, *layout(n, u), *rules(entry)], pack(*post, leaf, fixed)))


if __name__ == '__main__':
    begin(sys.argv[1])
    W.finish(prove())

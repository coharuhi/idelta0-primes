"""Build short witnesses. The cost at the next level is 8 b + 1."""
from records import *
import records as R0


def load(path, target='merge'):
    global h, B, U, m, K, C, Z, O, two, cap, full, open_, join_, append_, positive, empty, wide
    begin(path)
    h, B, U, m, K, C, Z, O, two, cap = R0.h, R0.B, R0.U, R0.m, R0.K, R0.C, R0.Z, R0.O, R0.two, R0.cap
    full = loadproof(target)
    if target == 'merge':
        open_, join_, append_ = split(full, 3)
    positive = R0.pos
    empty = T.empty
    wide = {Z: R0.pos, O: R0.large, two: R0.small}


def cost(b, n=8):
    res = b
    for _ in range(1, n):
        res = add(res, b)
    return res


def octuple(b):
    return cost(b)


def up(b):
    return suc(octuple(b))


def grow(v, s, t, le, p):
    def witness(ln, lw, good, mem):
        n, w = V(1350), V(1351)
        return proof(v, t, n, lt_le(ln, D.add_r(le, O)), w, lw, good, mem)
    return enclose(p, V(1350), V(1351), witness)


def expand():
    v, b, t = vv(1353, 3)
    return gens([v, b, t], intros([LE(b, t), certified(v, b)], grow(v, b, t, hyp(LE(b, t)), hyp(certified(v, b)))))


def lt_pair(q, lq, la, lb):
    # q*b+a < q*r if a<q, b<r and q>0.
    a = first(la)
    b, r = ends(lb)
    hi = H(flip(D.succmul(q, b)), D.add_l(mul(q, b), la))
    return lt_le(hi, D.times_l(lq, D.discard(b, r, lb)))


def tokenbound(k, s, x, y, z):
    p = s
    for digit_ in [z, y, x, wide[tag(k)]]:
        p = lt_pair(C, positive, digit_, p)
    return lt_le(p, R0.space)


def bottom_proof():
    facts = []
    i = V(1277)
    bad = hyp(LT(i, Z))
    none = intro_all([(i, Z)], absurd(bad, pa(5, i), row(Z, Z, i)))
    for j, (k, x, y, z) in enumerate(basewords()):
        v = code(two, k, x, y, z)
        bound = tokenbound(k, wide[two], wide[x], wide[y], wide[z])
        yes = choose_or(bottom(v), j, refl(v))
        why = choose_or([bigor(bottom(v)), rise(v, hits(Z, Z))], 0, yes)
        pr = apply(many(append_, (Z, empty), (Z, R0.top), (v, bound)), none, why)
        one = P.identity_eq(suc(Z), O)
        facts.append(rw(one, lambda b: certified(v, b), pr))
    return pack(*facts)


def bundled(items, L):
    n, w = V(1356), V(1357)
    return Bex(n, suc(L), Bex(w, K, AND(valid(n, w), conj(*(has(n, w, r) for r in items)))))


def add_one(items, b, old, each, room):
    # Union of already collected certificates and one further certificate.
    n, w, m, y, z = vv(1360, 5)
    size = len(items)

    def step(ln, lw, g, prev, lm, ly, f, mem):
        t = add(n, m)
        le = plus_bounds(D.from_succ(n, cost(b, size - 1), ln), D.from_succ(m, b, lm))
        more = cost(b, size)
        bound = pa(15, more)
        for kk in range(size, 8):
            bound = le_le(bound, D.in_sum(cost(b, kk), b))
        within = le_lt(le, le_lt(bound, room))
        possible = apply(at(many(join_, (w, lw), (y, ly)), n, m), g, f, lt_trans(within, at(D.gt, h)))

        def union(lz, data):
            good, left_, right_ = split(data, 3)
            ps = split(prev, size - 1) + (mem,)
            new = [use(inst(side, r, proj(e, 0)), e)
                 for side, r, e in zip([left_] * (size - 1) + [right_], items, ps)]
            return intro_exists(bundled(items, more), [(t, D.bounded_succ(le)), (z, lz)], pair(good, pack(*new)))
        return get(possible, z, union)
    return enclose(old, n, w, lambda *a: enclose(each, m, y, lambda *d: step(*a, *d)))


def build(k):
    r, c, b = vv(1366, 3)
    vs = vars_(k, 1370)
    out, dep = extend(r, c, k, vs)
    dest = code(*out)
    args = [(r, C), (c, r), (b, cap)] + [(x, r) for x in vs]
    cond = [LT(O, r), EQ(twice(c), r), LT(sq(r), C), LT(octuple(b), h)]
    big, half, sc, room = map(hyp, cond)
    items = [code(*d) for d in dep]
    hs = [certified(v, b) for v in items]
    old = hyp(hs[0])
    for i in range(1, len(items)):
        old = add_one(items[:i + 1], b, old, hyp(hs[i]), room)
    n, w = vv(1385, 2)

    def collect(ln, lw, valid_, all_):
        lt = D.from_succ(n, cost(b, len(items)), ln)
        for j in range(len(items), 8):
            lt = le_le(lt, D.in_sum(cost(b, j), b))
        sub = le_lt(lt, room)
        inputs = [(x, hyp(LT(x, r))) for x in vs]
        body = pair(refl(dest), all_)
        test = hits(n, w)
        side = intro_exists(branch(dest, test, r, c, k), inputs, body)
        cases_ = choose_or([branch(dest, test, r, c, u) for u in '+*'], int(k == '*'), side)
        ex = intro_exists(rise(dest, test), [(r, hyp(LT(r, C))), (c, hyp(LT(c, r)))], pack(big, half, sc, cases_))
        why = choose_or([bigor(bottom(dest)), rise(dest, test)], 1, ex)

        def pair_bound(term):
            _, u, x = W.expr[term]
            y = W.expr[u][2]
            return lt_trans(lt_pair(r, lt_trans(pa(6), big), hyp(LT(x, r)), hyp(LT(y, r))), sc)
        bound = tokenbound(k, sc, *map(pair_bound, out[2:]))
        pr = apply(many(append_, (w, lw), (n, sub), (dest, bound)), valid_, why)
        return grow(dest, suc(n), up(b), D.add_r(lt, O), pr)
    return close(args, cond + hs, enclose(old, n, w, collect))


def prove():
    return finish_frame(pack(open_, expand(), bottom_proof(), build('+'), build('*')))


if __name__ == '__main__':
    load(sys.argv[1])
    W.finish(prove())

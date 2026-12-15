"""Relate each marked low digit to a lane of the tiled word test."""
from tile_word import *
from raised import grow_dy
import descend as Dec


def member(x):
    return literal(220, [x], W.Z)


def hit0(K, N, M, p, w, y):
    u = V(2990)
    return Bex(u, M, AND(member(u), outcome(K, N, M, p, w, y, u)))


def padded(K, N, M, p, j, y):
    return low_word(p, j, lambda t, r: hit0(K, N, M, t, r, y))


def deterministic_letter(M):
    l, y, u, v = vv(2991, 4)
    return every([(l, num(16)), (y, M), (u, M), (v, M)], [letter0(M, l, y, u), letter0(M, l, y, v)], EQ(u, v))


def prove():
    K, N, M, D0, d, l, y, v, a, r, u, t = vv(2600, 12)
    Z, O = W.Z, W.O
    B = num(16)
    n = rep(D0, 2)
    p = rep(d, 2)
    U = mul(B, p)
    hs = [*walk_conditions(K, N, M, D0), smooth.dy(D0), deterministic_letter(M)]
    *ground, dD, det = map(hyp, hs)
    laws = proj(apply(at(reuse.copy('walk_recurrence'), K, N, M, D0), *ground), 1)
    idx = [(d, suc(D0)), (l, B), (y, M), (v, M)]
    ld, ll, ly, lv = [h for _, h in slots0(idx)]
    dy, fit, letter = map(hyp, [smooth.dy(d), LE(U, n), letter0(M, l, y, v)])
    law = use(split(use(inst(laws, d, ld), dy), 3)[2], fit)
    pp = lt_le(proj(dy, 0), grow_le(proj(dy, 0), 2))
    prod = smooth.products()
    dn = grow_dy(prod, dD, 2)
    dU = grow_dy(prod, use(at(smooth.dy_double(), d), dy), 2)
    eq, _, _ = setup_normal()
    dU = rw(eq(rep(twice(d), 2), U), smooth.dy, dU)
    val = apply(at(Dec.divide(smooth.dy_half()), U, n), fit, dU, dn)
    word = ap(B, r, l)
    lr = hyp(LT(r, p))
    old = hyp(hit0(K, N, M, p, r, v))
    new = hyp(hit0(K, N, M, U, word, y))

    def point(lu):
        return many(law, (r, lr), (l, ll), (u, lu), (y, ly))

    def pull(lu, hit):
        mem, motion = split(hit)

        def select(lt, body):
            at0, link = split(body)
            e = apply(many(det, (l, ll), (y, ly), (t, lt), (v, lv)), link, letter)
            marked = rw(e, lambda k: outcome(K, N, M, p, r, k, u), at0)
            return give(old.f, u, lu, pair(mem, marked))
        return get(use(proj(point(lu), 0), motion), t, select)

    def push(lu, hit):
        mem, motion = split(hit)
        clause = proj(point(lu), 1)
        step = use(clause, give(-W.expr[clause.f][1], v, lv, pair(motion, letter)))
        return give(new.f, u, lu, pair(mem, step))
    link = intro_all([(r, p)], pair(intro(new.f, get(new, u, pull)), intro(old.f, get(old, u, push))))

    def edit(x, z):
        tag, args = PN.locate(x)
        if tag in (219, 221) and len(args) == 2:
            return hit0(K, N, M, *args, y if tag == 219 else v)
        return R(x, z)
    tile = at(expand.copy('tile_word', edit), n, p, a, l)
    j = V(711)

    def read(la, e):
        rr = V(2981)
        mapped = intro_all([(rr, p)], inst(link, rr, hyp(LT(rr, p))))
        return at(apply(tile, pp, proj(dn, 0), e, ll, mapped), j)
    result = get(val, a, read)
    left0 = tiled0(n, ap(B, j, l), lambda k: padded(K, N, M, U, k, y))
    right0 = padded(K, N, M, p, j, v)
    assert result.f == bothways(left0, right0)
    return gens([K, N, M, D0], intros(hs, intro_all(idx, intros([dy.f, fit.f, letter.f], gen(j, result)))))


if __name__ == '__main__':
    init_int(sys.argv[1])
    emit_lk.finish(sys.argv[1], prove())

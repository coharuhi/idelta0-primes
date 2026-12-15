"""Supply a low representative for each input under all dyadic fourth-power alphabet sizes."""
from radix16 import *


def letter0(M, l, y, u):
    return literal(217, [M, l, y], u)


def all_letters(K, N, M):
    l, u, y = vv(2944, 3)
    B = num(16)
    return [every([(l, B), (u, M)], [], Bex(y, M, letter0(M, l, y, u))),
            every([(l, B), (u, M), (y, M)], [letter0(M, l, y, u)], outcome(K, N, M, B, l, y, u))]


def total_word(K, N, M, p):
    w, u, y = vv(2947, 3)
    return every([(w, p), (u, M)], [], Bex(y, M, outcome(K, N, M, p, w, y, u)))


def gate_laws(K, N, M, D0):
    p = V(2950)
    return [laws1(K, N)[0], separates(K, N)[0], identity0(K), *all_letters(K, N, M),
            every(alphabet_step(D0, p), powers16(D0, p), joinstage(K, p))]


def prove():
    K, N, M, D0, p, d, r, l, v, y = vv(2951, 10)
    Z, O = W.Z, W.O
    p = V(2940)
    B = num(16)
    hs = gate_laws(K, N, M, D0)
    obs, avail, identity, letters, works, steps = map(hyp, hs)
    init, advance = split(at(reuse.copy('walk_link'), K, N, M))

    def edit(t, v):
        tag, args = PN.locate(t)
        if tag == 218 and v == Z and len(args) == 1:
            return total_word(K, N, M, args[0])
        return R(t, v)
    induct = at(expand.copy('radix16', edit), D0)
    w, u, b = vv(2947, 3)
    lw = hyp(LT(w, O))
    lu = hyp(LT(u, M))
    unit = inst(apply(init, avail, identity), u, lu)
    e = D.anti(D.from_succ(w, Z, H(flip(trans(pa(3, Z, O), pa(1, O))), lw)), pa(5, w))
    hit = rw(flip(e), lambda i: outcome(K, N, M, O, i, u, u), unit)
    empty = intro_all([(w, O), (u, M)], give(Bex(b, M, outcome(K, N, M, O, w, b, u)), u, lu, hit))
    pp, bound = map(hyp, powers16(D0, p))
    lp = hyp(LT(p, suc(rep(D0, 2))))
    extend = apply(at(advance, p), obs, apply(inst(steps, p, lp), pp, bound))
    prior = hyp(total_word(K, N, M, p))
    U = mul(B, p)
    large = hyp(LT(w, U))
    pb = at(D.zgt, num(15))
    pieces = proj(use(at(reuse.copy('unpack_label'), B), pb), 0)
    split_word = inst(at(pieces, p), w, H(pa(12, B, p), large))

    def decode(ll, lr, match):
        def do(lv, prev, ly, letter):
            tag = use(many(works, (l, ll), (v, lv), (y, ly)), letter)
            new = apply(many(extend, (r, lr), (l, ll), (u, lu), (v, lv), (y, ly)), prev, tag)
            actual = rw(flip(match), lambda i: outcome(K, N, M, U, i, y, u), new)
            return give(Bex(b, M, outcome(K, N, M, U, w, b, u)), y, ly, actual)
        first = many(prior, (r, lr), (u, lu))
        return get(first, v, lambda *ar: get(many(letters, (l, ll), (v, ar[0])), y, lambda *bs: do(*ar, *bs)))
    res = intro_all([(w, U), (u, M)], wrap_ex(split_word, [l, r], decode))
    grow = intro_all(alphabet_step(D0, p), intros([pp.f, bound.f, prior.f], res))
    return gens([K, N, M, D0], intros(hs, apply(induct, empty, grow)))


if __name__ == '__main__':
    init_int(sys.argv[1])
    emit_lk.finish(sys.argv[1], prove())

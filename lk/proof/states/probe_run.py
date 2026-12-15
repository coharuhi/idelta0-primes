"""One small state per processed word. Different probes never have to be packed together."""
from state_digit import *


def run0(K, J, L, a, j, h, x, u, G=place, see=probe, advance=transition):
    p = V(2782)

    def rule(j, h, x, l, w):
        return local_rule(K, J, j, h, x, l, w, lambda x, u: see(a, x, u), lambda l, s, t: advance(a, l, s, t))
    tape = tape0(K, J, L, j, h, p, x, G, rule)
    out = readout(K, J, j, p, u, lambda s: see(a, x, s))
    return Bex(p, L, AND(tape, out))


def prove():
    K, J, L, N, a, x, j, h, u, v, p, r, l = vv(2783, 13)
    Z, O = W.Z, W.O
    hs = laws0(K, J, L)
    data = list(map(hyp, hs))
    pk, pl = data[:2]
    control = list(map(hyp, laws1(K, N)))
    idx = [(a, K), (x, N)]
    la, lx = [v for _, v in slots0(idx)]

    def val(j, h, u):
        return run0(K, J, L, a, j, h, x, u)

    def rule(j, h, x, l, w):
        return local_rule(K, J, j, h, x, l, w, lambda x, u: probe(a, x, u), lambda l, s, t: transition(a, l, s, t))

    def edit(t, v):
        tag, args = PN.locate(t)
        if tag == 212 and len(args) == 4:
            return rule(*args, v)
        return R(t, v)
    read, law = split(many(apply(at(reuse.copy('state_digit'), K, J, L, N), pk, *control), *slots0(idx)))
    unique = use(proj(apply(at(expand.copy('unique_tape', edit), K, J, L, x), *data), 0), law)
    ext = apply(at(expand.copy('extend_tape', edit), K, J, L, x), *data)
    length = at(expand.copy('tape_length', edit), K, J, L, x)
    seed = hyp(probe(a, x, u))
    init = proj(apply(at(length, Z), *data), 0)
    out = pair(intro(EQ(J, J), seed), intro(LT(J, J), absurd(hyp(LT(J, J)), pa(15, J), residue(K, Z, u))))
    start = intro_all([(u, K)], intro(seed.f, give(val(J, Z, u), Z, pl, pair(init, out))))
    args = [(j, suc(J)), (h, L), (u, K), (v, K)]
    lj, lh, lu, lv = [v for _, v in slots0(args)]
    first, second = hyp(val(j, h, u)), hyp(val(j, h, v))

    def compare(lp, one, lr, two):
        t1, r1 = split(one)
        t2, r2 = split(two)
        e = apply(many(unique, (j, lj), (h, lh), (p, lp), (r, lr)), t1, t2)
        aligned = rw(flip(e), lambda y: readout(K, J, j, y, v, lambda s: probe(a, x, s)), r2)
        return apply(many(read, (j, lj), (p, lp), (u, lu), (v, lv)), r1, aligned)
    result = get(first, p, lambda *ar: get(second, r, lambda *bs: compare(*ar, *bs)))
    alone = intro_all(args, intros([first.f, second.f], result))
    tail = [(j, J), (h, L), (l, K), (u, K), (v, K)]
    lj, lh, ll, lu, lv = [v for _, v in slots0(tail)]
    old = hyp(val(suc(j), h, u))
    move = hyp(transition(a, l, u, v))

    def forward(lp, body):
        valid, read = split(body)
        tag = give(rule(j, p, x, l, v), u, lu, pair(read, move))
        updated = apply(proj(many(ext, (j, lj), (h, lh), (p, lp), (l, ll), (v, lv)), 0), valid, tag)
        word, state = ap(K, h, l), ap(K, p, v)
        limit = split(apply(at(length, word), *data), 3)[2]
        bound = apply(at(limit, j, state), lt_trans(lj, at(D.gt, J)), updated)
        e = hyp(EQ(j, J))
        status = pair(intro(e.f, absurd(D.L(e, lj), pa(15, J), probe(a, x, v))), intro(lj.f, last_digit(K, pk, p, v, lv)))
        return give(val(j, word, v), state, bound, pair(updated, status))
    step = intro_all(tail, intros([old.f, move.f], get(old, p, forward)))
    return gens([K, J, L, N], intros([*hs, *laws1(K, N)], intro_all(idx, pack(start, alone, step))))


if __name__ == '__main__':
    sums.init(sys.argv[1])
    smooth.Z, smooth.O = W.Z, W.O
    emit_lk.finish(sys.argv[1], prove())

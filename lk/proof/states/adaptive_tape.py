"""Install modulo-affine choices and arithmetic places in the bounded tape induction."""
from affine_choice import *
import inst as expand, pairednodes as PN


def entry(q, m, Q, J, C, j, p, h, x, F=fixed):
    def lookup(a, d):
        return actual_place(q, m, Q, a, d)

    def rule(i, t, x, l, w):
        return choice(q, m, Q, C, i, t, x, l, w, F)
    return tape0(rep(q, 16), J, rep(Q, 16), j, p, h, x, lookup, rule)


def prove():
    q, m, Q, J, C, b, x, j, p, h, g, l, w = vv(2715, 13)
    Z, O = W.Z, W.O
    _, _, _, _, _, B, K, L = fan(q, Q, J, C, b)
    guards = base_laws(q, m, J, Q)
    hs = [*guards, LT(Z, C), functional(Q, J, C, b)]
    *base, pc, fun = map(hyp, hs)
    places0 = split(apply(at(reuse.copy('places'), q, m, J, Q), *base), 7)

    def edit(t, v):
        tag, args = PN.locate(t)
        if tag == 211 and len(args) == 1:
            return actual_place(q, m, Q, args[0], v)
        if tag == 212 and len(args) == 4:
            return choice(q, m, Q, C, *args, v)
        return R(t, v)
    tape = lambda j, p, h: entry(q, m, Q, J, C, j, p, h, x)
    lx = hyp(LT(x, twice(b)))

    def ready(name, *extra):
        return apply(at(expand.copy(name, edit), K, J, L, x, *extra), *places0)
    det = inst(apply(at(reuse.copy('affine_choice'), q, m, Q, J, C, b), *map(hyp, hs)), x, lx)
    always = use(proj(ready('unique_tape'), 0), det)
    idx = [(j, suc(J)), (p, L), (h, L), (g, L)]
    one = intro_all(idx, many(always, *slots0(idx)))
    print('unique', W.proofs, flush=True)
    shift = ready('extend_tape')
    length = at(expand.copy('tape_length', edit), K, J, L, x)
    first = proj(apply(at(length, Z), *places0), 0)
    idx = [(j, J), (p, L), (h, L), (l, K), (w, K)]
    lj, lp, lh, ll, lw = [t for _, t in slots0(idx)]
    old = hyp(tape(suc(j), p, h))
    action = hyp(choice(q, m, Q, C, j, h, x, l, w))
    nxt = apply(proj(many(shift, *slots0(idx)), 0), old, action)
    P0, H0 = ap(K, p, l), ap(K, h, w)
    assert nxt.f == tape(j, P0, H0)
    cut0 = split(apply(at(length, P0), *places0), 3)[2]
    short = apply(at(cut0, j, H0), lt_trans(lj, at(D.gt, J)), nxt)
    law = intro_all(idx, intros([old.f, action.f], pair(short, nxt)))
    return gens([q, m, Q, J, C, b], intros(hs, intro_all([(x, twice(b))], pack(places0[1], first, one, law))))


if __name__ == '__main__':
    init_int(sys.argv[1])
    emit_lk.finish(sys.argv[1], prove())

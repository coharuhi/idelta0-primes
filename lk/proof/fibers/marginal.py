"""A translated word has exactly the same marked count at every fixed offset."""
from affine_counts import *
import affine_counts as AC


def shifted(s, a, u):
    return AF.rem(add(a, s), u)


def preimage(s):
    v = V(605)
    return lambda a: Bex(v, AC.N, AND(yes(v), shifted(s, a, v)))


def prove():
    N, Z, O = AC.N, AC.Z, AC.O
    s, a, u, l, r = vv(600, 5)
    y, z = vv(471, 2)
    i, w, x, k = V(503), V(504), V(505), V(514)
    pos = hyp(LT(Z, N))
    perm = proj(use(at(reuse.copy('affine'), N, O), pos), 0)
    total, func, onto, inj = split(at(perm, s), 4)
    marked = preimage(s)
    ly, lz, li, lx, lw = map(hyp, [LT(y, N), LT(z, N), LT(i, N), LT(x, N), LT(w, bound(N))])

    def relation(u, a):
        return shifted(s, a, u)

    def reverse(a, u):
        return shifted(s, a, u)

    def small(targ, rel, unique):
        one = apply(many(unique, (i, li), (y, ly), (z, lz)), hyp(rel(i, y)), hyp(rel(i, z)))
        proof = intro_all([(y, N), (z, N)], intros([rel(i, y), rel(i, z)], one))
        sub = facts(N, lambda x: rel(i, x))
        rule = use(sub[3], proof)
        return intro_all([(i, N)], intro(targ(i), intro_all([(w, bound(N))], inst(rule, w, lw))))

    def direct(lu, data):
        return give(Bex(k, N, AND(yes(k), relation(k, x))), u, lu, data)

    def inverse(la, step):
        hit = give(marked(a), x, lx, pair(hyp(yes(x)), step))
        return give(Bex(k, N, AND(marked(k), reverse(k, x))), a, la, pair(hit, step))
    fwd = intro_all([(x, N)], intro(marked(x), get(hyp(marked(x)), u, direct)))
    back = intro_all([(x, N)], intro(yes(x), get(inst(onto, x, lx), a, inverse)))
    pre, ran, le = split(apply(apply_bound(N, N, O, marked, yes, relation), small(yes, relation, inj), fwd), 3)
    print("image", W.proofs, flush=True)
    ge = split(apply(apply_bound(N, N, O, yes, marked, reverse), small(marked, reverse, func), back), 3)[2]
    A, B = hyp(count(N, marked, l)), hyp(count(N, yes, r))
    ll, lr = hyp(LT(l, bound(N))), hyp(LT(r, bound(N)))
    uv = apply(many(le, (l, ll), (r, lr)), A, B)
    vu = apply(many(ge, (r, lr), (l, ll)), B, A)
    eq = D.anti(AC.derive(l, r, uv), AC.derive(r, l, vu))
    last = intro_all([(l, bound(N)), (r, bound(N))], intros([A.f, B.f], eq))
    return gens([*AC.frm, N, s], intros([*frame0([N]), pos.f], pack(pre, ran, last)))


if __name__ == '__main__':
    setup_state(sys.argv[1])
    emit_lk.finish(sys.argv[1], prove())

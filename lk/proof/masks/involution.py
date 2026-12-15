"""Read the source and destination of each wire. Every partial shear is self-inverse."""
from lanes import *
import lanes as Lanes


def init0(path):
    setup(path)
    global n, u, V0, B, e, k, l, d, y, z, a, b, c, r, p, t, i, j, Z, O, h, g, v, delta, f0, f1, N, high
    n, u, V0, B, e, k, l, d, y, z, a, b, c, r, p, t, i, j = vv(3550, 18)
    Z, O = W.Z, W.O
    h, g, v = vv(3580, 3)
    delta, f0, f1 = vv(3600, 3)
    high = add(n, delta)
    N = twice(high)


def word0(k, y, z):
    return changegraph(shift(k, y, z), edit)


def label(k, y, t):
    return changegraph(mask(k, y, t), edit)


def read0(i, y):
    j = V(3603)
    return Bex(j, u, AND(loc(i, j), bit(j, y)))


def wiring():
    lhs, rhs, diff, each, one, distinct = map(hyp, inputs())
    yb, zb, kb = map(hyp, [LT(y, u), LT(z, u), LT(k, suc(n))])
    short = D.from_succ(k, n, kb)
    tr = hyp(word0(k, y, z))

    def read_at(i, li, d, ld, g, y):
        def found(lv, f):
            a, b = split(f)
            eq = apply(many(one, (i, li), (d, ld), (v, lv)), g, a)
            return rw(flip(eq), lambda p: bit(p, y), b)
        yes = get(hyp(read0(i, y)), v, found)
        no = give(read0(i, y), d, ld, pair(g, hyp(bit(d, y))))
        return equiv(read0(i, y), bit(d, y), yes, no)

    def dest(i, li):
        return H(pa(1, N), consecutive(add(i, delta), high, f0, Z, add_lt(li, delta), lhs))

    def src(i, li):
        return H(pa(1, N), consecutive(i, high, f1, Z, lt_le(li, D.in_sum(n, delta)), rhs))
    li = hyp(LT(i, n))

    def signal(ld, proof):
        dd, hit = split(proof)

        def impossible(lt, f):
            sel = proj(f, 0)
            lt0 = lt_le(lt, short)
            bad = apply(many(distinct, (into(t), dest(t, lt0)), (outof(i), src(i, li)), (d, ld)), sel, hit)
            return absurd(bad, separate(add(t, delta), i, f0, f1, lhs, rhs, diff), -EQ(Z, Z))
        no = prove_by_contra(label(k, y, d), refl(Z), get(hyp(label(k, y, d)), t, impossible))
        info = use(inst(tr, d, ld), dd)
        same = boole(iff(bit(d, y), bit(d, z)), [bit(d, y), bit(d, z), no.f], info, no)

        def one0(y):
            return read_at(outof(i), src(i, li), d, ld, hit, y)
        return combine_iff(combine_iff(one0(y), same), reflect(one0(z)))
    stable = intro_all([(i, n)], get(inst(each, outof(i), src(i, li)), d, signal))
    for0 = split(apply(at(reuse.copy('lanes'), n, u, delta, f0, f1), *map(hyp, inputs())), 4)
    unique = for0[2]

    def target(ld, proof):
        dd, hit = split(proof)
        cond = AND(LT(i, k), control(i, y))

        def known(lt, f):
            which, flag = split(f)
            same = apply(many(unique, (i, li), (t, lt_le(lt, short)), (d, ld)), hit, which)
            return pair(L(same, lt), rw(same, lambda j: control(j, y), flag))
        forward = get(hyp(label(k, y, d)), t, known)
        back = give(label(k, y, d), i, proj(hyp(cond), 0), pair(hit, proj(hyp(cond), 1)))
        matched = equiv(label(k, y, d), cond, forward, back)

        def one0(y):
            return read_at(into(i), dest(i, li), d, ld, hit, y)
        read = use(inst(tr, d, ld), dd)
        x0, w0 = read0(into(i), y), read0(into(i), z)
        target = iff(w0, xor(x0, cond))
        return boole(target, [x0, w0, bit(d, y), bit(d, z), label(k, y, d), cond], matched, one0(y), one0(z), read)
    effect = intro_all([(i, n)], get(inst(each, into(i), dest(i, li)), d, target))
    J = V(2450)
    dj, lj = hyp(Y.dy(J)), hyp(LT(J, u))

    def side(reverse):
        e, f = (z, y) if reverse else (y, z)

        def same(lt, proof):
            yes, truth = split(proof)
            common = inst(stable, t, lt_le(lt, short))
            new = use(proj(common, int(reverse)), truth)
            return give(label(k, f, J), t, lt, pair(yes, new))
        return get(hyp(label(k, e, J)), t, same)
    match = equiv(label(k, y, J), label(k, z, J), side(False), side(True))
    swap = boole(iff(bit(J, y), xor(bit(J, z), label(k, z, J))),
           [bit(J, y), bit(J, z), label(k, y, J), label(k, z, J)], use(inst(tr, J, lj), dj), match)
    reverse = intro_all([(J, u)], intro(dj.f, swap))
    out = intro_all([(k, suc(n)), (y, u), (z, u)], intro(tr.f, pack(stable, effect, reverse)))
    return out, for0


def prove():
    action, steps = wiring()
    dy = hyp(Y.dy(u))
    total, unique, change0 = split(apply(at(expand.copy('shear_prefix', edit), n, u), dy, *steps), 3)
    drift = apply(at(expand.copy('shear_change', edit), n, u, V0, B, e), dy, *steps)
    return gens([n, u, delta, f0, f1], intros([dy.f, *inputs()], pack(total, unique, change0, action, gens([V0, B, e], drift))))


if __name__ == '__main__':
    init0(sys.argv[1])
    W.finish(prove())

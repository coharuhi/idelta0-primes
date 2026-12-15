"""Combine the independent-word and affine-label identities with actual aligned forest sums."""
from exact_leaves import *


def nextword(i, y):
    return tagged(313, [i, y], W.Z)


def preceding(c, i, y):
    return tagged(314, [c, i, y], W.Z)


def second(k, y, v):
    return tagged(315, [k, y], v)


def field(pair):
    return lambda a, t, k, v: tagged(316 + int(pair), [a, t, k], v)


def forest_sum(w, s, T, frm=None):
    K = mul(w, w)
    return lambda t, y, v: scan(K, s, lambda a, v: T(a, t, y, v), K, v, frm=frm)


def hit_affine(w, c, l, y, H=word):
    a, b = vv(655, 2)
    j, r = V(605), V(220)
    dest = add(a, mul(c, b))
    rem = Bex(r, suc(dest), EQ(dest, add(mul(w, r), j)))
    return Bex(a, w, Bex(b, w, AND(EQ(l, add(mul(w, b), a)), AND(EQ(b, b), Bex(j, w, AND(H(j, y), rem))))))


def hit_joint(w, l, y, H=word, G=nextword):
    a, b = vv(655, 2)
    return Bex(a, w, Bex(b, w, AND(EQ(l, add(mul(w, b), a)), AND(G(b, y), H(a, y)))))


def hit_first(w, c, l, y):
    i = V(1590)
    return AND(hit_affine(w, c, l, y), Ball(i, W.Z, -preceding(i, l, y)))


def forest_conditions(w, s, f):
    K = mul(w, w)
    return [*guards(K, s), guards(K, W.O)[6], guards(w, W.O)[7], LT(W.Z, w)]


def prove():
    u, w, s, f, c = vs = vv(1130, 5)
    K = mul(w, w)
    small, big = suc(mul(w, s)), suc(mul(K, s))
    y, z, x, b = V(1501), *vv(1510, 3)
    i, j, r = vv(1550, 3)
    orig = hyp(exact(u, w, s, entry, word))
    extra = hyp(exact(u, w, s, second, nextword))
    hs = forest_conditions(w, s, f)
    *fr, unit, low, pw = map(hyp, hs)
    ly, lz, lx, lb = [p for a, p in slots0([(y, u), (z, big), (x, small), (b, small)])]
    old = law(orig, y, ly, x, lx, hyp(entry(W.Z, y, x)))
    new = law(extra, y, ly, b, lb, hyp(second(W.Z, y, b)))

    def label_atom(t, v):
        tag, args = locate(t)
        if tag in (146, 147) and v == W.Z:
            return [word, nextword][tag - 146](*args, y)
        return R(t, v)
    major, indep = split(law(expand.copy('label_counts', label_atom), *frame(), w, c, *fr[:6], unit, fr[7], low, pw))

    def reduce():
        def atom(t, v):
            tag, args = locate(t)
            if tag == 146:
                return hit_first(w, c, *args, y)
            if tag == 147:
                return hit_affine(w, c, *args, y)
            return R(t, v)
        general = law(expand.copy('count_transfer', atom), *frame(), K, *fr[:6], unit, fr[7])
        h, a = V(1590), V(471)
        full = hit_first(w, c, a, y)
        bare = hit_affine(w, c, a, y)
        misses = intro_all([(h, W.Z)], absurd(hyp(LT(h, W.Z)), pa(5, h), -preceding(h, a, y)))
        match = equiv(full, bare, proj(hyp(full), 0), pair(hyp(bare), misses))
        return use(proj(general, 0), intro_all([(a, K)], match))
    simplify = reduce()
    norm = setup_normal()[0]

    def variant(pair0):
        T = field(pair0)
        column = forest_sum(w, s, T)

        def atom(t, v):
            tag, args = locate(t)
            if tag == 182 and len(args) == 3:
                return T(*args, v)
            if tag == 183 and len(args) == 2:
                return hit_joint(w, *args) if pair0 else hit_first(w, c, *args)
            return R(t, v)
        proof = law(expand.copy('count_tree', atom), *frame(), K, u, s, f, *fr, unit)
        forest = hyp(-W.expr[proof.f][1])
        rules0, leaf = split(use(proof, forest))
        claim = column(W.O, y, z)
        numerical = law(leaf, y, ly, z, lz, hyp(claim))

        def reading(li, parts0):
            count0, a = split(parts0)

            def root(lr, parts1):
                labels, val = split(parts1)
                if pair0:
                    def other(lj, parts2):
                        count1, d = split(parts2)
                        actual = law(indep, i, li, j, lj, r, lr, count0, count1, labels)
                        both = P.both(a, d, mul)
                        left0 = lift(val, lambda v: mul(s, v))
                        here = lift(actual, lambda t: mul(s, mul(s, t)))
                        return combine(left0, here, norm(D.data(here)[1], D.data(both)[1]), flip(both))
                    return get(new, j, other)
                label = law(simplify, r, lr, labels)
                actual = law(major, i, li, r, lr, count0, label)
                tie = lift(a, lambda v: mul(w, v))
                here = lift(actual, lambda t: mul(s, t))
                return combine(val, here, norm(D.data(here)[1], D.data(tie)[1]), flip(tie))
            return get(numerical, r, root)
        same = get(old, i, reading)
        flags = [claim, entry(W.Z, y, x)] + ([second(W.Z, y, b)] if pair0 else [])
        idx = [(y, u), (z, big), (x, small)] + ([(b, small)] if pair0 else [])
        ready = intro_all(idx, intros(flags, same))
        have, one, step = split(rules0, 3)
        return intros([*([extra.f] if pair0 else []), forest.f], pack(have, step, ready))
    return gens([*frame(), *vs], intros([*hs, orig.f], pair(variant(False), variant(True))))


if __name__ == '__main__':
    run(prove)

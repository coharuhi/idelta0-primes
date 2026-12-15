"""Decode the initial and final padded counts at any chosen leaf, including a zero count."""
from product_blocks import *
from word_data import count, indicator


def count_cap(w):
    return suc(mul(w, W.O))


def padded(i, y):
    return tagged(310, [i, y], W.Z)


def word(i, y):
    return tagged(311, [i, y], W.Z)


def marked(y):
    return tagged(312, [y], W.Z)


def compatibility(u, w, F, G):
    y, i = vv(2630, 2)
    return every([(y, u), (i, w)], [], iff(F(i, y), G(i, y)))


def reading(u, w, s, T, F, frm=None):
    y, i, t = V(3623), V(3403), V(3637)

    def value(v):
        return count(w, lambda r: F(r, y), v, frm)
    cap = suc(mul(w, s))
    return Ball(y, u, AND(Bex(i, count_cap(w), value(i)), every([(t, count_cap(w))], [value(t)],
            AND(LT(mul(s, t), cap), T(W.Z, y, mul(s, t))))))


def exact(u, w, s, T, H, frm=None):
    y, x, i = vv(1540, 3)
    output = Bex(i, count_cap(w), AND(count(w, lambda r: H(r, y), i, frm), EQ(x, mul(s, i))))
    return every([(y, u), (x, suc(mul(w, s)))], [T(W.Z, y, x)], output)


def constant(u, w, s, T, F):
    y, x = vv(1540, 2)
    return every([(y, u), (x, suc(mul(w, s)))], [T(W.Z, y, x)], indicator(F(y), x, mul(w, s)))


def prove():
    n, u, w, s = vs = vv(1130, 4)
    c = mul(w, s)
    y, x, i = vv(1540, 3)
    j = V(471)
    idx = [(y, u), (x, suc(c))]
    hs = [*guards(w, W.O), rules(n, u, c, W.Z, W.Z)[1], reading(u, w, s, entry, padded)]
    *fr, unique, source = map(hyp, hs)
    init = hyp(compatibility(u, w, padded, lambda j, y: marked(y)))
    end = hyp(compatibility(u, w, padded, word))
    ly, lx = [p for _, p in slots0(idx)]
    lj = hyp(LT(j, w))
    current = hyp(entry(W.Z, y, x))

    def substitute(a, v):
        tag, args = locate(a)
        if tag in (146, 147) and v == W.Z:
            return [padded, word][tag - 146](*args, y)
        return R(a, v)
    earlier, all0, none = split(law(expand.copy('count_transfer', substitute), *frame(), w, *fr), 3)
    match = use(earlier, intro_all([(j, w)], law(end, y, ly, j, lj)))
    full0, empty = split(law(init, y, ly, j, lj))
    yes = use(all0, intro_all([(j, w)], use(empty, hyp(marked(y)))))
    no = use(none, intro_all([(j, w)], prove_by_contra(padded(j, y), use(full0, hyp(padded(j, y))), hyp(-marked(y)))))
    exists, clause = split(inst(source, y, ly))

    def take(li, hit):
        lim, node = split(law(clause, i, li, hit))
        same = law(unique, W.Z, at(D.zgt, n), y, ly, x, lx, mul(s, i), lim, current, node)

        def reduce(proof, identity):
            e = law(proof, i, li, hit)
            return combine(same, lift(e, lambda k: mul(s, k)), identity)
        direct = pair(intro(marked(y), reduce(yes, pa(12, s, w))), intro(-marked(y), reduce(no, pa(9, s))))
        goal = Bex(i, count_cap(w), AND(count(w, lambda r: word(r, y), i), EQ(x, mul(s, i))))
        last = give(goal, i, li, pair(law(match, i, li, hit), same))
        # Keep the two endpoint conditions independent.
        return pair(intro(init.f, direct), intro(end.f, last))
    result = get(exists, i, take)

    def conclusion(flag, side):
        return intro(flag.f, intro_all(idx, intro(current.f, use(proj(result, side), flag))))
    out = pair(conclusion(init, 0), conclusion(end, 1))
    return gens([*frame(), *vs], intros(hs, out))


if __name__ == '__main__':
    run(prove)

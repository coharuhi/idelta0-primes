"""One fixed family of Boolean guesses implements both hybrid branches."""
from eight import *
import eight as E
from common_anchor import parts
from advance import or1, or2


def init9(path):
    global Z, O, u, capacity, n, M, j, s, advice, context, params
    E.init8(path)
    Z, O, u, capacity = E.Z, E.O, E.u, E.capacity
    n, M, j, s, advice = vv(2790, 5)
    context = vv(2795, 4)
    params = [n, M, u, capacity, j, s, advice, *context]


def literal(k, *vs):
    return R(sums.address(k, vs), W.Z)


def slot(i, r):
    return R(sums.address(9, [i]), r)


def suffix(s, i):
    return literal(10, s, i)


def test_word(extra, x):
    return literal(11, *extra, x)


def readback(table, i, z):
    return literal(12, table, i, z)


def source(i, z):
    return literal(13, i, z)


def hard(z):
    return literal(14, z)


def previous(j, i, f):
    k = V(2800)
    return Bex(k, n, AND(EQ(add(i, suc(k)), j), f(k)))


def segment(j, s, b, i, f):
    return conj(IF(LT(i, j), previous(j, i, f)), IF(EQ(i, j), b), IF(LT(j, i), suffix(s, i)))


def assignment(g, t):
    i = V(2740)
    return Bex(i, n, AND(slot(i, t), g(i)))


def word(g, c):
    t = V(2450)
    return Ball(t, u, IF(Y.dy(t), iff(bit(t, c), assignment(g, t))))


def evaluate(g, extra):
    c = V(2801)
    return Bex(c, u, AND(word(g, c), test_word(extra, c)))


def body(fields, z):
    j, s, table, b, *extra = fields
    return evaluate(lambda i: segment(j, s, EQ(b, O), i, lambda k: readback(table, k, z)), extra)


def leaf(z, b):
    return evaluate(lambda i: segment(j, s, b, i, lambda k: source(k, z)), context)


def guess(index, z):
    fields = vv(2772, 8)
    return PP.exists_([(x, u) for x in fields], AND(EQ(index, E.tree(fields, u)), body(fields, z)))


def plug(a, b):
    if b == W.Z:
        try:
            op, args = parts(a)
        except (ValueError, AssertionError, IndexError):
            return R(a, b)
        if op == 8 and len(args) == 9:
            return body(args[:8], args[-1])
    return R(a, b)


def table():
    k, z = vv(2570, 2)
    return Ball(k, n, Ball(z, M, iff(readback(advice, k, z), source(k, z))))


def bridge(z, b, agree, eqb, lz):
    # For every output word and every position compare the three segments.
    i, k, t, c = vv(2802, 4)

    def earlier(k):
        return readback(advice, k, z)

    def given(k):
        return source(k, z)

    def left0(i):
        return segment(j, s, EQ(b, O), i, earlier)

    def right0(i):
        return segment(j, s, eqb, i, given)

    def segment0(prior, new, way, eb):
        g = hyp(prior(i))
        a, f, last = split(g, 3)
        lt = hyp(LT(i, j))

        def here(lk, p):
            e, record = split(p)
            law = many(agree, (k, lk), (z, lz))
            value = use(proj(law, way), record)
            return give(previous(j, i, given if way == 0 else earlier), k, lk, pair(e, value))
        prev = get(use(a, lt), k, here)
        e = hyp(EQ(i, j))
        return pack(intro(lt.f, prev), intro(e.f, use(proj(eb, way), use(f, e))), last)

    def convert(prior, new, way, eb):
        def atword(lc, data):
            signs, answer = split(data)
            lt = hyp(LT(t, u))
            dt = hyp(Y.dy(t))
            before = use(inst(signs, t, lt), dt)

            def value0(F, G, d):
                def specific(li, info):
                    pos, valid = split(info)
                    value = cut(valid, segment0(F, G, d, eb))
                    assert value.f == G(i)
                    return give(assignment(G, t), i, li, pair(pos, value))
                return get(hyp(assignment(F, t)), i, specific)
            both = equiv(assignment(prior, t), assignment(new, t), value0(prior, new, way), value0(new, prior, 1 - way))
            step = combine_iff(before, both)
            r = V(2450)
            changed = intro_all([(t, u)], intro(dt.f, step))
            law = intro_all([(r, u)], inst(changed, r, hyp(LT(r, u))))
            return give(evaluate(new, context), c, lc, pair(law, answer))
        return get(hyp(evaluate(prior, context)), c, atword)
    return lambda eb: equiv(evaluate(left0, context), evaluate(right0, context),
                  convert(left0, right0, 0, eb), convert(right0, left0, 1, eb))


def build():
    z = V(2810)
    big = hyp(LT(O, u))
    pos = lt_trans(pa(6), big)
    credit = hyp(LE(up(u, 3), capacity))
    law = hyp(table())
    named = [j, s, advice, *context]
    guards = [hyp(LT(x, u)) for x in named]
    packed8 = apply(at(expand.copy('eight', plug), u, capacity), pos, credit)
    lz = hyp(LT(z, M))

    def branch(b, lb):
        fields = [j, s, advice, b, *context]
        values = [*guards[:3], lb, *guards[3:]]
        cost, rule = split(many(packed8, *zip(fields, values)))
        index = E.tree(fields, u)
        return index, cost, combine_iff(at(rule, z), bridge(z, b, law, EQ(b, O), lz)(equiv(EQ(b, O), EQ(b, O), hyp(EQ(b, O)), hyp(EQ(b, O)))))
    i0, c0, b0 = branch(Z, pos)
    i1, c1, b1 = branch(O, big)
    # Changing the current bit to the actual hard bit.
    def select(b, rule, on):
        eq = refl(O) if b == O else prove_by_contra(EQ(Z, O), L(hyp(EQ(Z, O)), pa(6)), pa(15, O))
        equiv_b = both_true(eq, on) if b == O else both_false(eq, on)
        tail = bridge(z, b, law, hard(z), lz)(equiv_b)
        return combine_iff(at(rule, z), tail)

    def raw(b, lb):
        values = [*guards[:3], lb, *guards[3:]]
        return proj(many(packed8, *zip([j, s, advice, b, *context], values)), 1)
    g0, g1 = guess(i0, z), guess(i1, z)
    sel = OR(AND(-hard(z), g0), AND(hard(z), g1))
    out = leaf(z, hard(z))

    def one(case, rule, flag):
        first = use(proj(rule, 0), proj(case, 1))
        second = use(proj(rule, 1), hyp(out))
        return first, second
    l = select(Z, raw(Z, pos), hyp(-hard(z)))
    r = select(O, raw(O, big), hyp(hard(z)))

    def side(index, pr):
        f = AND(hard(z) if index else -hard(z), g1 if index else g0)
        data = hyp(f)
        return cut(proj(data, 0), use(proj(pr, 0), proj(data, 1)))
    forward = cases(hyp(sel), side(0, l), side(1, r))
    backward = by_cases(hard(z), lambda on: or2(AND(-hard(z), g0), pair(on, use(proj(r, 1), hyp(out)))),
                    lambda off: or1(pair(off, use(proj(l, 1), hyp(out))), AND(hard(z), g1)))
    rule = equiv(sel, out, forward, backward)
    conclusion = intro_all([(z, M)], pack(rule, b0, b1))
    assumptions = [big.f, credit.f, *[p.f for p in guards], law.f]
    return gens(params, intros(assumptions, pack(c0, c1, conclusion)))


if __name__ == '__main__':
    init9(sys.argv[1])
    W.finish(build())

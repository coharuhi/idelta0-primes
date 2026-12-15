"""A sequence of conditional bit flips. Propagate the paired comparison between its endpoints."""
from halves import *
import sums


def init(path):
    A.init0(path)
    global n, u, V0, B, e, k, l, d, y, z, a, b, c, r, p, t, i, j, Z, O
    n, u, V0, B, e, k, l, d, y, z, a, b, c, r, p, t, i, j = vv(3550, 18)
    Z, O = sums.Z, sums.O = W.Z, W.O


def every(xs, fs, out):
    goal = chain(*fs, out)
    for x, bound in reversed(xs):
        goal = Ball(x, bound, goal)
    return goal


def val(i, y, x):
    return R(sums.address(31, [i, y]), x)


def root(i, p):
    return R(sums.address(32, [i]), p)


def gate(i, y):
    return R(sums.address(33, [i, y]), Z)


def relation(s, t, d):
    shift = graph(u, lambda i: bit(i, d), y, z)
    return every([(y, u), (z, u), (a, V0), (b, V0), (c, V0), (r, V0)],
          [shift, val(s, y, a), val(s, z, b), val(t, y, c), val(t, z, r)], LE(add(a, b), add(c, r)))


def upper(s, t, cost):
    return every([(p, B), (l, B)], [root(s, p), root(t, l)], LE(p, add(l, cost)))


def law(i, d):
    on = gate(i, y)
    step = every([(a, V0), (b, V0)], [val(suc(i), y, b)], AND(IF(on, IF(val(i, z, a), EQ(b, a))), IF(-on, IF(val(i, y, a), EQ(b, a)))))
    return every([(y, u), (z, u)], [change(u, d, y, z)], AND(iff(on, gate(i, z)), step))


def assumptions():
    return [Ball(i, suc(n), Bex(p, B, root(i, p))),
            Ball(i, suc(n), Ball(j, suc(n), W.A(d, IF(relation(i, j, d), upper(i, j, e))))),
            Ball(i, n, Bex(d, u, AND(Y.dy(d), law(i, d))))]


def symmetric(u, d, y, z, shift):
    v = V(2450)
    dv, lv = hyp(Y.dy(v)), hyp(LT(v, u))
    known = use(inst(shift, v, lv), dv)
    goal = iff(bit(v, y), xor(bit(v, z), EQ(v, d)))
    return intro_all([(v, u)], intro(dv.f, boole(goal, [bit(v, y), bit(v, z), EQ(v, d)], known)))


def fresh(pr, limit):
    xs = vv(3570, 2)
    args = [(h, hyp(LT(h, limit))) for h in xs]
    return intro_all([(h, limit) for h in xs], many(pr, *args))


def prove():
    source, hypoth, slots = map(hyp, assumptions())
    mask = reuse.copy('singlemask')

    def prop(i):
        return AND(upper(i, Z, mul(i, e)), upper(Z, i, mul(i, e)))

    def invariant(i):
        return IF(LE(i, n), prop(i))
    # The zero-step bound needs uniqueness of the starting root. It follows
    # here from the separate single-valuedness hypothesis.
    unique = every([(p, B), (l, B)], [root(Z, p), root(Z, l)], EQ(p, l))
    lp, ll = hyp(LT(p, B)), hyp(LT(l, B))
    s0, s1 = hyp(root(Z, p)), hyp(root(Z, l))
    eq0 = apply(many(hyp(unique), (p, lp), (l, ll)), s0, s1)
    first = P.adjust(same_le(eq0), p, add(l, mul(Z, e)))
    start = intro_all([(p, B), (l, B)], intros([s0.f, s1.f], first))
    base = intro(LE(Z, n), pair(start, start))
    enough = hyp(LE(suc(i), n))
    li = lt_le(at(D.gt, i), enough)
    low = lt_trans(li, at(D.gt, n))
    high = le_lt(enough, at(D.gt, n))
    prev = use(hyp(invariant(i)), weak_lt(li))

    def advance(ld, proof):
        dy, rule = split(proof)

        def local(reverse):
            (old, lo), (new, ln) = ((i, low), (suc(i), high)) if not reverse else ((suc(i), high), (i, low))
            vals = [(a, V0), (b, V0), (c, V0), (r, V0)]
            points = [(y, u), (z, u)]
            shifts = graph(u, lambda j: bit(j, d), y, z)
            move = use(proj(proj(use(at(mask, d, u, y, z), dy), 1), 0), hyp(shifts))
            args = [(xx, hyp(LT(xx, b0))) for xx, b0 in points]
            at_y = use(many(rule, *args), move)
            at_z = use(many(fresh(rule, u), *args[::-1]), symmetric(u, d, y, z, move))
            inputs = [val(old, y, a), val(old, z, b), val(new, y, c), val(new, z, r)]
            vs = list(map(hyp, inputs))
            old0, old1, new0, new1 = vs[2:] + vs[:2] if reverse else vs

            def fix(law, mv, entry, g, h):
                a0, b0 = [next(b for b in [a, b, c, r] if W.expr[t.f][2] == b) for t in (g, h)]
                hit = apply(many(fresh(proj(law, 1), V0), (a0, hyp(LT(a0, V0))), (b0, hyp(LT(b0, V0)))), h)
                return apply(proj(hit, entry), mv, g)

            def same(no):
                yes = prove_by_contra(gate(i, z), use(proj(proj(at_y, 0), 1), hyp(gate(i, z))), no)
                return P.both(fix(at_y, no, 1, old0, new0), fix(at_z, yes, 1, old1, new1), add)

            def swap(yes):
                also = use(proj(proj(at_y, 0), 0), yes)
                out = P.both(fix(at_y, yes, 0, old1, new0), fix(at_z, also, 0, old0, new1), add)
                return trans(out, pa(3, *W.expr[D.data(out)[1]][1:]))
            eq = by_cases(gate(i, y), swap, same)
            fee = same_le(eq if reverse else flip(eq))
            test = intro_all([*points, *vals], intros([shifts, *inputs], fee))
            return use(at(many(hypoth, (old, lo), (new, ln)), d), test)
        backward, forward = local(True), local(False)

        def join(earlier):
            s, t = (suc(i), Z) if earlier else (Z, suc(i))
            lhs, rhs = hyp(root(s, p)), hyp(root(t, l))

            def via(lr, mid):
                first, second = (backward, proj(prev, 0)) if earlier else (proj(prev, 1), forward)
                pre = apply(many(first, (p, lp), (r, lr)), lhs, mid)
                post = apply(many(second, (r, lr), (l, ll)), mid, rhs)
                tail = D.add_r(post, e if earlier else mul(i, e))
                return P.adjust(le_le(pre, tail), p, add(l, mul(suc(i), e)))
            end = get(inst(source, i, low), r, via)
            return intro_all([(p, B), (l, B)], intros([lhs.f, rhs.f], end))
        return pair(join(True), join(False))
    step = intro(enough.f, get(inst(slots, i, li), d, advance))
    final = use(at(induction(i, invariant(i), base, step), n), pa(15, n))
    return gens([n, u, V0, B, e], intros([*assumptions(), unique], final))


if __name__ == '__main__':
    init(sys.argv[1])
    W.finish(prove())

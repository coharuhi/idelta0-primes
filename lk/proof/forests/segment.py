"""Initial-interval lower estimate and singleton upper estimate for an arbitrary dyadic tree."""
import tree_blocks as B
from tree_blocks import *


def provision(path):
    init_blocks(path)
    for name in 'Z O q m J Q N A g t k v w x y u r l a h b z T c G eq adj derive rad dmax top first slots'.split():
        globals()[name] = getattr(B, name)


def occupied(i):
    idx = V(1332)
    return Bex(idx, i, mark(idx))


def pulse(i, w):
    return AND(IF(occupied(i), EQ(w, O)), IF(-occupied(i), EQ(w, Z)))


def clipped(i, w):
    return AND(IF(LT(i, T), EQ(w, i)), IF(LE(T, i), EQ(w, T)))


def single():
    a, b = vv(1333, 2)
    return every([(a, N), (b, N)], [mark(a), mark(b)], EQ(a, b))


def covers0():
    return Ball(k, T, mark(k))


def table(table0, i, case1, case2, yes, no):
    def witness(l, val, flag, prop):
        proof = refl(val)
        wrong = absurd(flag, hyp(-flag.f), prop)
        both = pair(intro(flag.f, proof), intro(-flag.f, wrong)) if flag.f == yes else pair(intro(yes, wrong), intro(-yes, proof))
        return give(Bex(w, suc(N), table0(i, w)), val, l, both)
    return by_cases(yes, lambda flag: witness(case1[0], case1[1], flag, case2[2]), lambda flag: witness(case2[0], case2[1], flag, case1[2]))


def prove():
    av, unique, step, leaves0 = split(hyp(laws(root, mark)), 4)
    cap = suc(A)
    lk, lv, lu, lr = map(hyp, [LT(k, N), LT(v, cap), LT(u, suc(N)), LT(r, suc(N))])
    one = hyp(single())
    bound = hyp(LE(T, N))
    enough = hyp(covers0())

    def has(i, li, upper):
        if upper:
            return table(pulse, i, (D.bounded_succ(use(pa(7, N), proj(slots, 0))), O, EQ(Z, O)),
                         (at(D.zgt, N), Z, EQ(O, Z)), occupied(i), None)
        return table(clipped, i, (li, i, EQ(T, i)), (D.bounded_succ(bound), T, EQ(i, T)), LT(i, T), None)

    def point_leaf(left0, right0, entry):
        def hit(flag):
            present = give(occupied(suc(k)), k, at(D.gt, k), flag)

            def exclude(lz, hz):
                same = apply(many(one, (z, lt_trans(lz, lk)), (k, lk)), hz, flag)
                return L(same, lz)
            impossible = get(hyp(occupied(k)), z, exclude)
            none = prove_by_contra(occupied(k), impossible, pa(15, k))
            low = use(proj(left0, 1), none)
            high = use(proj(right0, 0), present)
            return derive(add(v, mul(A, u)), mul(A, r), same_le(use(proj(entry, 0), flag)), P.scale(A, same_le(low)), P.scale(A, same_le(flip(high))))

        def empty(flag):
            def prior(yes):
                def advance(lz, hz):
                    return give(occupied(suc(k)), z, lt_trans(lz, at(D.gt, k)), hz)
                later = get(yes, z, advance)
                return same_le(trans(use(proj(left0, 0), yes), flip(use(proj(right0, 0), later))))

            def none(no):
                return left(flip(use(proj(left0, 1), no)), pa(5, r))
            inc = by_cases(occupied(k), prior, none)
            return derive(add(v, mul(A, u)), mul(A, r), same_le(use(proj(entry, 1), flag)), P.scale(A, inc))
        return by_cases(mark(k), hit, empty)

    def prefix_leaf(left0, right0, entry):
        def inside(lt):
            full = use(proj(entry, 0), inst(enough, k, lt))
            lo = use(proj(left0, 0), lt)
            high = by_cases(LT(suc(k), T), lambda l: same_le(use(proj(right0, 0), l)),
                lambda ge: left(flip(use(proj(right0, 1), ge)), ge))
            return derive(mul(A, r), add(v, mul(A, u)), P.scale(A, high), P.scale(A, same_le(flip(lo))), same_le(flip(full)))

        def outside(ge):
            lo = use(proj(left0, 1), ge)
            hi = use(proj(right0, 1), le_le(ge, weak_lt(at(D.gt, k))))
            return derive(mul(A, r), add(v, mul(A, u)), P.scale(A, same_le(trans(hi, flip(lo)))), pa(5, v))
        return by_cases(LT(k, T), inside, outside)

    def compare(upper):
        f = pulse if upper else clipped

        def sense(t, c):
            a = add(mul(t, v), mul(A, u))
            b = mul(A, r)
            if not upper:
                a, b = b, a
            return a, add(b, mul(t, mul(c, g)))
        fields = [(k, N), (v, cap), (u, suc(N)), (r, suc(N))]

        def tests(t):
            return [fit(t, k), root(t, k, v), f(low(t, k), u), f(high0(t, k), r)]

        def claim(t, c):
            return every(fields, tests(t), LE(*sense(t, c)))
        _, leaf, lo, hi = map(hyp, tests(O))
        lo = rw(smooth.one_l(k), lambda s: f(s, u), lo)
        hi = rw(smooth.one_l(suc(k)), lambda s: f(s, r), hi)
        hit = use(many(leaves0, (k, lk), (v, lv)), leaf)
        seed = (point_leaf if upper else prefix_leaf)(lo, hi, hit)
        begin = intro_all(fields, intros(tests(O), adj(seed, *sense(O, Z))))
        dt, parent = hyp(smooth.dy(t)), hyp(fit(twice(t), k))
        lt0, L0, R0 = step_data(t, k, lk, dt, parent)
        old = hyp(claim(t, c))
        _, hv, low0, high1 = map(hyp, tests(twice(t)))
        low0 = rw(eq(low(twice(t), k), low(t, L0[0])), lambda a: f(a, u), low0)
        high1 = rw(eq(high0(twice(t), k), high0(t, R0[0])), lambda a: f(a, r), high1)
        mid = high0(t, L0[0])

        def advance(lx, hx, ly, hy, lw, hw):
            l = apply(many(old, (L0[0], L0[1]), (x, lx), (u, lu), (w, lw)), L0[2], hx, low0, hw)
            r0 = apply(many(old, (R0[0], R0[1]), (y, ly), (w, lw), (r, lr)), R0[2], hy, hw, high1)
            rec = proj(apply(many(step, (t, lt0), (k, lk), (v, lv), (x, lx), (y, ly)), dt, parent, hv, hx, hy), 0 if upper else 1)
            return derive(*sense(twice(t), suc(c)), l, r0, P.scale(t, rec))

        def gather(info):
            i, li, bound0 = info
            return at_node(av, t, lt0, i, li, dt, bound0)
        mid0 = has(mid, D.bounded_succ(L0[2]), upper)
        pr = get(gather(L0), x, lambda *ar: get(gather(R0), y, lambda *bs: get(mid0, w, lambda *cs: advance(*ar, *bs, *cs))))
        next0 = gens([t, c], intros([dt.f, old.f], intro_all(fields, intros(tests(twice(t)), pr))))
        end = install_height(claim, begin, next0)

        def finish(lc, proof):
            def values(lu, lo, lr, hi):
                start = rw(flip(pa(9, N)), lambda b: f(b, u), lo)
                last = rw(eq(N, high0(N, Z)), lambda b: f(b, r), hi)
                pr = apply(many(proof, (Z, proj(slots, 0)), (v, lv), (u, lu), (r, lr)), fits_zero(), hyp(root(N, Z, v)), start, last)
                loss = P.scale(mul(N, g), D.from_succ(c, dmax, lc))
                charge = mul(N, mul(dmax, g))
                if upper:
                    small = by_cases(occupied(N), lambda p: same_le(use(proj(hi, 0), p)),
                         lambda p: left(flip(use(proj(hi, 1), p)), pa(5, O)))
                    return derive(mul(N, v), add(A, charge), pr, loss, P.scale(A, small), pa(5, mul(A, u)))
                top = use(proj(hi, 1), bound)

                def no(t0):
                    return trans(use(proj(lo, 1), t0), D.anti(t0, pa(5, T)))
                zero = by_cases(LT(Z, T), lambda p: use(proj(lo, 0), p), no)
                return derive(mul(A, T), add(mul(N, v), charge), pr, loss, P.scale(A, same_le(flip(top))), P.scale(A, same_le(zero)))
            return get(has(Z, at(D.zgt, N), upper), u, lambda *ar: get(has(N, at(D.gt, N), upper), r, lambda *bs: values(*ar, *bs)))
        return intro_all([(v, cap)], intro(root(N, Z, v), get(end, c, finish)))
    top0, sole = root_data(hyp(laws(root, mark)), A)
    point = intro(one.f, compare(True))
    initial = gen(T, intros([bound.f, enough.f], compare(False)))
    return gens(rad, intros([*first, laws(root, mark)], pack(top0, sole, point, initial)))


if __name__ == '__main__':
    provision(sys.argv[1])
    emit_lk.finish(sys.argv[1], prove())

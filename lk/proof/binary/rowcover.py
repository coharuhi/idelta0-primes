"""Given g=fv, write v=2u+e and send its row to the code 2(fu)+e."""
from rowshift import *


def prove():
    mod = Domain()
    m, f, r, w, v, t, i = vv(3070, 7)
    j = V(2662)
    a, b = V(505), V(514)
    dm = hyp(dy(m))
    lx = hyp(LT(a, m))
    point = add(m, a)
    hrow = lead_row(m, a, dm, lx)
    flag = exceptional(m, j)

    def goal(i):
        return AND(lowerrow(m, i, j), assignment(m, j, i, a))
    target = Bex(b, m, goal(b))

    def marked(bound, lr, data):
        slot0, tag, hit = split(data, 3)
        hf = hyp(LE(m, f))
        clash = intro_exists(flag, [(f, bound), (r, lr)], pack(slot0, tag, hf))
        lf = prove_by_contra(hf.f, clash, hyp(-flag))
        px = lt_le(proj(dm, 0), D.in_sum(m, a))

        def factor(_, g):
            def digit(odd, ew):
                c = mod.calc()
                p = M(f, v)
                t = c.val(p)
                arg = c.law('odd' if odd else 'even', f, v)
                val = combine(flip(arg), c.mul(refl(f), flip(ew)), c.match(M(f, w), point, g))
                if odd:
                    left0 = X(twice(t), f)
                    e = trans(c.add(flip(val), refl(f)), c.eq(X(left0, f), twice(t)))
                    leading = rw(e, lambda a: lead(a, m), apply(mod.sumlaws(c, point, f, m)[1], hrow, lf))
                    right0 = output(c, left0, val)
                else:
                    leading = rw(flip(val), lambda a: lead(a, m), hrow)
                    right0 = val
                _, lo, hi = split(leading, 3)
                lt = prove_by_contra(LE(m, t), hi, plus_bounds(hyp(LE(m, t)), hyp(LE(m, t))))
                target0 = make(t, odd)
                lower = le_le(lo, D.in_sum(twice(t), W.O)) if odd else lo
                upper0 = L(eq(add(suc(t), t), target0), le_lt(D.add_r(D.discard(t, m, lt), t), D.add_l(m, lt))) if odd else hi
                pf = times_pos(mod, c, f, w, c.match(M(f, w), point, g), px)[0]
                divisor = divide_on(mod, c, f, v, t, refl(t), pf)

                def choose(i, fix):
                    bad = hyp(LE(m, i))
                    li = prove_by_contra(bad.f, L(flip(fix), upper0), D.plus_l(m, bad))
                    half = select(fix if not odd else EQ(add(m, i), twice(t)), fix if odd else EQ(add(m, i), suc(twice(t))), odd)
                    old = intro_exists(mark(m, t, j), [(f, bound), (r, lr)], pack(slot0, tag, divisor))
                    lower0 = give(lowerrow(m, i, j), t, lt, pair(half, old))
                    info = pair(fix, right0)
                    alt = select(info if not odd else side(m, f, t, i, a, False), info if odd else side(m, f, t, i, a, True), odd)
                    assigned = intro_exists(assignment(m, j, i, a), [(f, lf), (r, lr), (t, lt)], pair(slot0, alt))
                    return give(target, i, li, pair(lower0, assigned))
                return c.finish(Y.gap_le(m, target0, i, lower, choose))
            return binary_cases(w, v, digit)
        return get(hit, w, factor)
    src = hyp(mrow(m, a, j))
    covered = intro_all([(a, m)], intro(src.f, wrap_ex(src, [f, r], marked)))
    return mod.finish(gen(m, intro(dm.f, gen(j, intro(-flag, covered)))))


if __name__ == '__main__':
    main(prove)

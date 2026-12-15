"""Use the affine label count for the conjunction of two separately defined hit events."""
from distributions import *


def single(c, pred):
    return unroll(full, shifted_event(c, pred))


def independent(x):
    return unroll(other, lambda b, a: yes(a))(x)


def source(x):
    return AND(single(AC.d, other)(x), single(AC.c, yes)(x))


def prove():
    N, q, c, d, P0, Z = AC.N, AC.q, AC.c, AC.d, AC.P0, AC.Z
    p, k, l, w, i, a, b, e, h, u, v, r = vv(1650, 12)
    x, j = V(471), V(621)
    big, small = bound(P0), bound(N)
    hs = [*frame0([P0, N, q]), LT(Z, N), LT(c, d), LT(d, q)]
    pos = hyp(hs[-3])
    high, low = split(hyp(source(x)))

    def read(la, lb, left, le, lh, right):
        eq0, test = split(left)
        eq1, test1 = split(right)
        same = D.compare(pos, b, h, *D.under(N, x, pos, b, a, la, eq0), *D.under(N, x, pos, h, e, le, eq1))
        view = rw(flip(same), lambda t: EQ(x, address(e, t)), eq1)
        code = cancel_left(trans(flip(eq0), view), a, e)

        def finish(lu, first, lv, second):
            mark1, hit1 = split(first)
            mark2, hit2 = split(second)
            move = rw(flip(code), lambda t: AF.value(d, t, b, v), rw(flip(same), lambda t: AF.value(d, e, t, v), hit2))
            line = intro_exists(packet(x, u, v), [(a, la), (b, lb)], pack(eq0, hit1, move))
            tail = give(on_second(x, u), v, lv, pair(mark2, line))
            return give(both0(x), u, lu, pair(mark1, tail))
        return get(proj(test, 1), u, lambda *xs: get(proj(test1, 1), v, lambda *ys: finish(*xs, *ys)))
    cover = wrap_ex(low, [a, b], lambda *xs: wrap_ex(high, [e, h], lambda *ys: read(*xs, *ys)))
    sub = use(facts(P0, source, both0)[4], intro_all([(x, P0)], intro(source(x), cover)))
    rule = apply(at(reuse.copy('affine_counts'), *AC.frm, N, q, c, d), *map(hyp, hs))
    have, one, two, ineq = split(rule, 4)
    print('joint', W.proofs, flush=True)
    lw, li = map(hyp, [LT(w, big), LT(i, big)])
    actual, model = map(hyp, [count(P0, source, w), count(P0, independent, i)])

    def conclude(lp, hp, lk, hk, ll, hl):
        y = V(624)
        ly = hyp(LT(y, small))
        col = count(N, yes, y)
        same = apply(many(facts(N, yes)[1], (y, ly), (k, lk)), hyp(col), hk)
        cond = intro_all([(j, N), (y, small)], intros([other(j), col], same))
        _, _, rect = rectangles0(other, lambda b, a: yes(a), k, pos, cond)
        product = apply(many(rect, (i, li), (l, ll)), model, hl)
        joint = apply(many(ineq, (p, lp), (k, lk), (l, ll)), hp, hk, hl)
        le = apply(many(sub, (w, lw), (p, lp)), actual, hp)
        return le_le(le, right(lift(flip(product), lambda a: mul(q, a)), joint))
    end = get(have, p, lambda *xs: get(one, k, lambda *ys: get(two, l, lambda *zs: conclude(*xs, *ys, *zs))))
    return gens([*AC.frm, N, q, c, d], intros(hs, intro_all([(w, big), (i, big)], intros([actual.f, model.f], end))))


if __name__ == '__main__':
    setup_state(sys.argv[1])
    emit_lk.finish(sys.argv[1], prove())

"""One marginal at an arbitrary offset coefficient, and one independent rectangle."""
from distributions import *


def prove():
    n, sq, c = AC.N, AC.P0, AC.c
    b, y = V(621), V(624)
    k, l, h, r, v = vv(640, 5)
    small, big = bound(n), bound(sq)
    pos = hyp(LT(AC.Z, n))
    hs = frame0([sq, n]) + [pos.f]
    lk, ll, lh, lr, ly = [hyp(LT(x, m)) for x, m in [(k, small), (l, small), (h, big), (r, big), (y, small)]]
    mark, mark2 = hyp(count(n, yes, k)), hyp(count(n, other, l))
    rect = lambda b, a: yes(a)
    A = shifted_event(c, yes)
    paircount = hyp(count(sq, unroll(other, rect), r))
    single = hyp(count(sq, unroll(full, A), h))
    same = facts(n, yes)[1]
    exact = apply(many(same, (y, ly), (k, lk)), hyp(count(n, yes, y)), mark)
    condition = intro_all([(b, n), (y, small)], intros([other(b), count(n, yes, y)], exact))
    _, _, indep = rectangles0(other, rect, k, pos, condition)
    product = apply(many(indep, (r, lr), (l, ll)), paircount, mark2)
    result = intro_all([(k, small), (l, small), (r, big)], intros([mark.f, mark2.f, paircount.f], product))
    root = at(reuse.copy('marginal'), *AC.frm, n, mul(c, b))
    margin = split(apply(root, *map(hyp, frame0([n])), pos), 3)[2]
    rowhit = hyp(count(n, lambda a: A(b, a), y))
    equal = apply(many(margin, (y, ly), (k, lk)), rowhit, mark)
    cond = intro_all([(b, n), (y, small)], intros([full(b), rowhit.f], equal))
    _, supply, rule = rectangles0(full, A, k, pos, cond)
    all0 = count_all(n)

    def end(lv, hit):
        label = apply(many(rule, (h, lh), (v, lv)), single, hit)
        same = use(inst(all0, v, lv), hit)
        return trans(label, lift(same, lambda t: mul(k, t)))
    major = intro_all([(k, small), (h, big)], intros([mark.f, single.f], get(supply, v, end)))
    return gens([*AC.frm, n, c], intros(hs, pair(major, result)))


if __name__ == '__main__':
    setup_state(sys.argv[1])
    emit_lk.finish(sys.argv[1], prove())

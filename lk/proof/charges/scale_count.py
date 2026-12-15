"""The sum of scaled indicator leaves is exactly the scale times the original short count."""
from word_data import *
import counts as C


def prove():
    w, s = vv(2400, 2)
    j, v, a, p, b, t = vv(2402, 6)
    Z, O = W.Z, W.O
    test = lambda i: tagged(230, [i], Z)
    f = lambda i, a: tagged(231, [i], a)
    cap = suc(s)
    match = every([(j, w), (v, cap)], [f(j, v)], indicator(test(j), v, s))
    hs = [*guards(w, s), guards(w, O)[6], *array(w, s, f), match]
    *fr, unit, full, same, agree = map(hyp, hs)
    C.Z, C.O, C.frm, C.high = Z, O, frame(), rep(frame()[0], 17)
    C.guards = guards(w, O)[:7]
    col = C.Count(w, test)
    PT.i, PT.t = vv(3880, 2)
    have, _, zero, step = prefix(w, s, f, fr, full, same)
    big = suc(mul(w, s))
    idx = [(a, big), (b, col.bound)]
    la, lb = [l for _, l in slots0(idx)]

    def val(k, x):
        return scan(w, s, f, k, x, 3880)

    def given(k):
        return [val(k, a), col.val(k, b)]

    def inv(k):
        return IF(LE(k, w), every(idx, given(k), EQ(a, mul(s, b))))
    initial = use(inst(zero, a, la), hyp(val(Z, a)))
    start = combine(initial, flip(pa(9, s)), lift(flip(col.initial(b)), lambda r: mul(s, r)))
    base = intro(LE(Z, w), intro_all(idx, intros(given(Z), start)))
    long = hyp(LE(suc(j), w))
    lj = lt_le(at(D.gt, j), long)
    old = use(hyp(inv(j)), weak_lt(lj))

    def advance(ls, fs):
        lp, lt, lv = ls
        prev, earlier, current = fs
        before = apply(many(old, (p, lp), (t, lt)), prev, earlier)
        addend = apply(many(step, (j, lj), (a, la), (p, lp), (v, lv)), hyp(val(suc(j), a)), prev, current)
        read = use(many(agree, (j, lj), (v, lv)), current)

        def pick(flag):
            side = int(flag.f != test(j))
            change = use(proj(read, side), flag)
            factor = flip(pa(9 if side else 10, s))
            acc = cut(earlier, col.step(j, lj, b, t, lt, flag))
            return combine(addend, P.both(before, trans(change, factor), add),
                           flip(pa(14, s, t, Z if side else O)), lift(flip(acc), lambda r: mul(s, r)))
        return by_cases(test(j), pick, pick)
    inputs = [(p, at(have, j)), (t, at(col.exists, j)), (v, inst(full, j, lj))]
    more = intro(long.f, intro_all(idx, intros(given(suc(j)), choose_all(inputs, advance))))
    law0 = use(at(induction(j, inv(j), base, more), w), pa(15, w))
    return gens([*frame(), w, s], intros(hs, pack(at(have, w), at(col.exists, w), law0)))


if __name__ == '__main__':
    run(prove)

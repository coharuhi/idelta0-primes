"""Both exact marginals, the independent product, and paired domination with the same counts."""
from marginal import *


def unroll(enabled, f):
    a, b = vv(655, 2)
    return lambda x: Bex(a, AC.N, Bex(b, AC.N, AND(EQ(x, address(a, b)), AND(enabled(b), f(b, a)))))


def shifted_event(c, pred):
    v = V(605)
    return lambda b, a: Bex(v, AC.N, AND(pred(v), shifted(mul(c, b), a, v)))


def count_all(n):
    v, i, u = vv(651, 3)
    p = Count(n, full)

    def inv(i):
        return IF(LE(i, n), every([(v, bound(n))], [p.val(i, v)], EQ(v, i)))
    lv = hyp(LT(v, bound(n)))
    base = intro(LE(W.Z, n), intro_all([(v, bound(n))], intro(p.val(W.Z, v), p.initial(v))))
    step = hyp(LE(suc(i), n))
    li = lt_le(at(D.gt, i), step)
    old = use(hyp(inv(i)), weak_lt(li))

    def advance(lu, prev):
        eq = use(inst(old, u, lu), prev)
        return cut(prev, trans(p.step(i, li, v, u, lu, refl(i)), lift(eq, suc)))
    pr = get(at(p.exists, i), u, advance)
    nxt = intro(step.f, intro_all([(v, bound(n))], intro(p.val(suc(i), v), pr)))
    return use(at(induction(i, inv(i), base, nxt), n), pa(15, n))


def shape0(enabled, f, pos):
    n, b, a, r, s = AC.N, V(621), V(622), V(657), V(658)
    lb, la = hyp(LT(b, n)), hyp(LT(a, n))
    idx = address(a, b)
    cell0 = lambda b, a: AND(enabled(b), f(b, a))
    left0 = hyp(unroll(enabled, f)(idx))

    def decode(lr, ls, info):
        same, entry = split(info)
        l1, h1 = D.under(n, idx, pos, b, a, la, refl(idx))
        l2, h2 = D.under(n, idx, pos, s, r, lr, same)
        eq = D.compare(pos, b, s, l1, h1, l2, h2)
        same = rw(flip(eq), lambda t: EQ(idx, address(r, t)), same)
        e = cancel_left(same, a, r)
        return rw(flip(e), lambda t: cell0(b, t), rw(flip(eq), lambda t: cell0(t, r), entry))
    small = intro(left0.f, wrap_ex(left0, [r, s], decode))
    back = intro(cell0(b, a), intro_exists(left0.f, [(a, la), (b, lb)], pair(refl(idx), hyp(cell0(b, a)))))
    return intro_all([(b, n), (a, n)], pair(small, back))


def rectangles0(enabled, f, k, pos, size):
    n, ns = AC.N, AC.P0

    def edit(t, v):
        tag, args = PN.locate(t)
        if v == W.Z:
            if tag == 148 and len(args) == 1:
                return unroll(enabled, f)(*args)
            if tag == 149 and len(args) == 1:
                return enabled(*args)
            if tag == 150 and len(args) == 2:
                return f(*args)
        return R(t, v)
    rule = at(expand.copy('rectangles', edit), *AC.frm, n, k)
    return split(apply(rule, *map(hyp, frame0([ns, n])), pos, shape0(enabled, f, pos), size), 3)


def prove():
    n, sq, Z, O, c, d, q = AC.N, AC.P0, AC.Z, AC.O, AC.c, AC.d, AC.q
    b, y = V(621), V(624)
    k, l, h, m, p, r, v = vv(640, 7)
    small, big = bound(n), bound(sq)
    pos, less, upper = map(hyp, [LT(Z, n), LT(c, d), LT(d, q)])
    hs = frame0([sq, n, q]) + [pos.f, less.f, upper.f]
    bs = [(k, small), (l, small), (h, big), (m, big), (p, big), (r, big)]
    lk, ll, lh, lm, lp, lr = [hyp(LT(*x)) for x in bs]
    ly = hyp(LT(y, small))
    mark, mark2 = hyp(count(n, yes, k)), hyp(count(n, other, l))
    rect = lambda b, a: yes(a)
    A = shifted_event(c, yes)
    B = shifted_event(d, other)
    data = list(map(hyp, [count(sq, unroll(full, A), h), count(sq, unroll(full, B), m), count(sq, unroll(other, rect), p), count(sq, both0, r)]))
    same = facts(n, yes)[1]
    exact = apply(many(same, (y, ly), (k, lk)), hyp(count(n, yes, y)), mark)
    condition = intro_all([(b, n), (y, small)], intros([other(b), count(n, yes, y)], exact))
    avail, _, indep = rectangles0(other, rect, k, pos, condition)
    product = apply(many(indep, (p, lp), (l, ll)), data[2], mark2)

    def independent_exists(fn):
        return facts(sq, fn)[0]
    all0 = count_all(n)
    print("product", W.proofs, flush=True)

    def rebadge(t, v):
        tag, args = PN.locate(t)
        if v == Z and tag == 146 and len(args) == 1:
            return other(*args)
        return R(t, v)

    def margin(coef, test, row, total, lt, proof, obs, lobs, event):
        root = reuse.copy('marginal') if test == yes else expand.copy('marginal', rebadge)
        law = split(apply(at(root, *AC.frm, n, mul(coef, b)), *map(hyp, frame0([n])), pos), 3)[2]
        rowhit = hyp(count(n, lambda a: row(b, a), y))
        equal = apply(many(law, (y, ly), (total, lt)), rowhit, proof)
        cond = intro_all([(b, n), (y, small)], intros([full(b), rowhit.f], equal))
        _, supply, rule = rectangles0(full, row, total, pos, cond)

        def end(lv, hit):
            label = apply(many(rule, (obs, lobs), (v, lv)), event, hit)
            same = use(inst(all0, v, lv), hit)
            return trans(label, lift(same, lambda t: mul(total, t)))
        return get(supply, v, end)
    first = margin(c, yes, A, k, lk, mark, h, lh, data[0])
    print("first", W.proofs, flush=True)
    second = margin(d, other, B, l, ll, mark2, m, lm, data[1])
    print("second", W.proofs, flush=True)
    aa = at(reuse.copy("affine_counts"), *AC.frm, n, q, c, d)
    pair_av, word1, word2, upper0 = split(apply(aa, *map(hyp, hs)), 4)
    le = apply(many(upper0, (r, lr), (k, lk), (l, ll)), data[3], mark, mark2)
    final = right(lift(flip(product), lambda t: mul(q, t)), le)
    claim = intro_all(bs, intros([mark.f, mark2.f, *[d.f for d in data]], pack(first, second, product, final)))
    counts = [word1, word2, *map(independent_exists, [unroll(full, A), unroll(full, B), unroll(other, rect)]), pair_av]
    return gens([*AC.frm, n, q, c, d], intros(hs, pack(*counts, claim)))


if __name__ == '__main__':
    setup_state(sys.argv[1])
    emit_lk.finish(sys.argv[1], prove())

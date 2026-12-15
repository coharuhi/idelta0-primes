"""Three generator-prefix tests are precisely the leaves of the decoded hybrid."""
from rows import *
import rows as R0


def init2(path):
    R0.init1(path)
    global h, B, U, m, K, Z, O, M, N, J, Q, n, w, s, cur, params, limit, context, u
    h, B, U, m, K, Z, O = A.h, A.B, A.U, A.m, A.K, W.Z, W.O
    M, N, J, Q = C.params
    n, w, s, cur = C0.n, C0.w, C0.s, C0.cur
    params = C0.params
    limit = C0.limit
    context = vv(2817, 4)
    u = V(3070)


def outslot(i, r):
    return R(sums.address(9, [i]), r)


def suffix(y, i):
    t = V(2741)
    return Bex(t, u, conj(Y.dy(t), outslot(i, t), bit(t, y)))


def prior0(i, z, p):
    k = V(2800)
    return Bex(k, n, AND(EQ(add(i, suc(k)), cur), previous(k, z, p)))


def out(i, j, x, y):
    return AND(IF(LT(i, j), actual(x, i)), IF(LE(j, i), suffix(y, i)))


def segment(i, z, p, y, flag):
    return conj(IF(LT(i, cur), prior0(i, z, p)), IF(EQ(i, cur), flag), IF(LT(cur, i), suffix(y, i)))


def code(g, t):
    i = V(2740)
    return Bex(i, n, AND(outslot(i, t), g(i)))


def word(g, c):
    t = V(2450)
    return Ball(t, u, IF(Y.dy(t), iff(bit(t, c), code(g, t))))


def evaluate(g):
    c = V(2801)
    return Bex(c, u, AND(word(g, c), atom(11, *context, c)))


def prefix_test(j, x, y):
    return evaluate(lambda i: out(i, j, x, y))


def leaf(z, p, y, flag):
    return evaluate(lambda i: segment(i, z, p, y, flag))


def changed(y, f, test):
    i = V(3074)
    return Ball(i, n, AND(IF(EQ(i, cur), iff(suffix(f, i), test)),
                  IF(LT(cur, i), iff(suffix(f, i), suffix(y, i)))))


def congruent(g, h, agree):
    i, k, t, c = vv(2802, 4)

    def forward(src, dst, d):
        def particular(li, pr):
            read = use(proj(inst(agree, i, li), d), proj(pr, 1))
            return give(code(dst, t), i, li, pair(proj(pr, 0), read))
        return get(hyp(code(src, t)), i, particular)
    change = equiv(code(g, t), code(h, t), forward(g, h, 0), forward(h, g, 1))

    def swap(src, dst, change):
        def swap0(lc, proof):
            lt, dt = hyp(LT(t, u)), hyp(Y.dy(t))
            before = use(inst(proj(proof, 0), t, lt), dt)
            core = intro_all([(t, u)], intro(dt.f, combine_iff(before, change)))
            r = V(2450)
            full = intro_all([(r, u)], inst(core, r, hyp(LT(r, u))))
            return give(evaluate(dst), c, lc, pair(full, proj(proof, 1)))
        return get(hyp(evaluate(src)), c, swap0)
    return equiv(evaluate(g), evaluate(h), swap(g, h, change), swap(h, g, reflect(change)))


def reduce1(f, index, yes, negatives):
    def make(g, depth, count):
        if count == 1:
            fs = [g]
        else:
            fs = [-W.expr[-g][1]]
            v = -W.expr[-g][2]
            while len(fs) < count - 1:
                fs.append(-W.expr[-v][1])
                v = -W.expr[-v][2]
            fs.append(v)
        rules = [None] * count
        for i in range(count):
            if i == index:
                rules[i] = intro(yes.f, hyp(end(fs[i])))
            else:
                missed = negatives[i]
                rules[i] = intro(-missed.f, absurd(missed, hyp(-missed.f), end(fs[i])))
        return equiv(g, end(fs[index]), use(split(hyp(g), count)[index], yes), pack(*rules))
    return make(f, 0, len(negatives) + 1)


def prove():
    z, P0, x, p = vv(3031, 4)
    y, y0, y1 = vv(3071, 3)
    i, k, other = vv(3075, 3)
    inputs = [*params, z, P0, x, p]
    guards, lemma = open0(at(reuse.copy('rows'), *inputs), 18)
    past, here = split(lemma)
    lc = hyp(LT(cur, n))
    li = hyp(LT(i, n))
    # For i < cur there is exactly the required earlier offset.
    def earlier_eq(lt):
        def diff(k, eq):
            inc = trans(lift(pa(3, k, O), lambda v: add(i, v)), trans(flip(pa(2, i, O, k)), eq))
            small = lt_le(at(D.gt, k), D.in_sum(suc(k), i))
            lk = lt_trans(H(inc, H(pa(3, suc(k), i), small)), lc)
            claimed = give(earlier(x, k), i, li, pair(inc, hyp(actual(x, i))))
            prior = use(proj(at(past, k), 0), claimed)
            return give(prior0(i, z, p), k, lk, pair(inc, prior))
        claim = Y.gap_le(suc(i), cur, k, D.discard(i, cur, lt), diff)

        def unique(lk, g):
            def extract(lj, f):
                eq = trans(proj(f, 0), flip(proj(g, 0)))
                rev = combine(pa(3, suc(k), other), eq, pa(3, i, suc(k)))
                pos = cancel_left(rev, other, i)
                return move(pos, lambda j: actual(x, j), proj(f, 1))
            return get(use(proj(at(past, k), 1), proj(g, 1)), other, extract)
        back = get(hyp(prior0(i, z, p)), k, unique)
        return equiv(actual(x, i), prior0(i, z, p), claim, back)

    def branch(f, flag, truth):
        long = f == y
        j = suc(cur) if long else cur

        def g(i):
            return out(i, j, x, f)

        def h(i):
            return segment(i, z, p, y, flag)

        def at_i(lt, prior):
            return reduce1(g(i), 0, lt, {1: lt}) if prior else reduce1(g(i), 1, lt, {0: lt})

        def small(lt):
            left = at_i(lt_trans(lt, at(D.gt, cur)) if long else lt, True)
            right0 = reduce1(h(i), 0, lt, {1: neq(lt), 2: weak_lt(lt)})
            return combine_iff(combine_iff(left, earlier_eq(lt)), reflect(right0))

        def same(e):
            right0 = reduce1(h(i), 1, e, {0: same_le(flip(e)), 2: same_le(e)})
            if long:
                left = at_i(L(flip(e), at(D.gt, cur)), True)
                link = move(flip(e), lambda j: iff(actual(x, j), flag), here)
            else:
                left = at_i(same_le(flip(e)), False)
                link = use(proj(inst(truth, i, li), 0), e)
            return combine_iff(combine_iff(left, link), reflect(right0))

        def late(lt):
            right0 = reduce1(h(i), 2, lt, {0: weak_lt(lt), 1: neflip(neq(lt))})
            left = at_i(D.discard(cur, i, lt) if long else weak_lt(lt), False)
            if not long:
                left = combine_iff(left, use(proj(inst(truth, i, li), 1), lt))
            return combine_iff(left, reflect(right0))
        matched = intro_all([(i, n)], tri(i, cur, small, same, late))
        return congruent(g, h, matched)
    b0, b1 = EQ(Z, O), EQ(O, O)
    no, yes = hyp(changed(y, y0, b0)), hyp(changed(y, y1, b1))
    statement = pack(branch(y, hard(p), None), branch(y0, b0, no), branch(y1, b1, yes))
    return gens([*inputs, u, y, y0, y1, *context], intros([*guards, lc.f, no.f, yes.f], statement))


if __name__ == '__main__':
    init2(sys.argv[1])
    W.finish(prove())

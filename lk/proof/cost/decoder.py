"""One-sided reconstruction. Predicate instances expand to ordinary LK."""
from common_anchor import *


def init_decoder(path):
    init(path)
    global n, m, Y, H0, D0, y, c, z, r, K, i, j, t, u, pp, Codes
    n, m, Y, H0, D0, y, c, z, r = vs(550, 9)
    K = V(3700)
    i, j, t, u, pp = vs(3701, 5)
    Codes = [V(451), V(452), V(480), V(500), V(481), V(482), *vs(550, 5), *vs(580, 3)]


def truth_at(y):
    return tagged(24, y)


def through(y, c, z, r):
    return tagged(25, y, c, z, r)


def real(y, r, w):
    return tagged(26, y, r, w)


def passed(y, r, w):
    return tagged(27, y, r, w)


def fits(z, c, w):
    return tagged(28, z, c, w)


def starts(w):
    return tagged(29, w)


def wins(y, c, z, r):
    return Bex(t, K, conj(passed(y, r, t), fits(z, c, t), starts(t)))


def answer(y, c, z):
    return Bex(i, m, AND(through(y, c, z, i), wins(y, c, z, i)))


def failure(y, r):
    return Bex(t, K, AND(real(y, r, t), -passed(y, r, t)))


def rival(y, r, c):
    return AND(-truth_at(y), Bex(j, m, AND(through(y, c, j, r), wins(y, c, j, r))))


def error(y, c, z):
    a = answer(y, c, z)
    return -AND(IF(truth_at(y), a), IF(a, truth_at(y)))


def charge_for(y, c, z, r):
    return conj(error(y, c, z), through(y, c, z, r), OR(truth_at(y), wins(y, c, z, r)))


def translate(x, b):
    if b != W.Z:
        return R(x, b)
    try:
        tag, xs = parts(x)
    except (ValueError, AssertionError, IndexError):
        return R(x, b)
    if 16 <= tag <= 19:
        return [failure, rival, error, charge_for][tag - 16](*xs)
    return R(x, b)


def solve():
    main = at(expand.copy('common_anchor', translate), *Codes)
    premises = []
    while main.f > 0 and W.expr[main.f][0] == '|':
        a = -W.expr[main.f][1]
        premises.append(a)
        main = use(main, hyp(a))
    hyps = premises[:-3]

    def guard(bounds, f):
        for x, b in reversed(bounds):
            f = Ball(x, b, f)
        hyps.append(f)
        return many(hyp(f), *((x, hyp(LT(x, b))) for x, b in bounds))
    box = [(y, Y), (c, n)]
    sample = box + [(z, m)]
    cell = sample + [(r, m)]
    z0 = V(575)
    prior = box + [(r, m), (z0, m), (z, m)]
    eta = V(570)
    covers = guard(sample, Bex(eta, m, through(y, c, z, eta)))
    distinct = guard(prior, chain(through(y, c, z0, r), through(y, c, z, r), EQ(z0, z)))
    actual = guard([(y, Y), (r, m)], Bex(pp, K, real(y, r, pp)))
    agrees = guard(cell + [(pp, K)], chain(through(y, c, z, r), real(y, r, pp), truth_at(y),
                                         AND(fits(z, c, pp), starts(pp))))
    flag = truth_at(y)
    on, off = hyp(flag), hyp(-flag)
    err = hyp(error(y, c, z))
    bit = answer(y, c, z)
    target = Bex(eta, m, charge_for(y, c, z, eta))
    och = OR(flag, wins(y, c, z, r))
    yes = get(covers, r, lambda l, hit: give(target, r, l, pack(err, hit,
        cases(truth(och), hyp(och), absurd(on, proj(hyp(-och), 0), och)))))
    # A false positive has an accepting curve, use that very curve as the charge.
    def send_win(l, d):
        hit, success = split(d)
        disj = cases(truth(och), hyp(och), absurd(success, proj(hyp(-och), 1), och))
        return give(target, r, l, pack(err, hit, disj))
    has = prove_by_contra(-bit, pair(otherwise(flag, bit), otherwise(bit, flag)), err)
    no = get(has, r, send_win)
    first = intro_all(sample, intro(err.f, decide(flag, yes, no)))
    ch = hyp(charge_for(y, c, z, r))
    wrong, hit, choice = split(ch, 3)
    # A false negative forces the genuine polynomial to fail.
    no_bit = prove_by_contra(bit, pair(intro(flag, hyp(bit)), intro(bit, on)), wrong)

    def inspect(l, real0):
        evidence = cut(l, apply(agrees, hit, real0, on))
        passed0 = hyp(passed(y, r, pp))
        accepted = give(wins(y, c, z, r), pp, l, pair(passed0, evidence))
        one = give(bit, r, hyp(LT(r, m)), pair(hit, accepted))
        fail = prove_by_contra(passed0.f, one, no_bit)
        return give(failure(y, r), pp, l, pair(real0, fail))
    actual_fail = get(actual, pp, inspect)
    accept = wins(y, c, z, r)
    win = cases(choice, absurd(on, off, accept), hyp(accept))
    competitor = pair(off, give(Bex(j, m, AND(through(y, c, j, r), wins(y, c, j, r))), z, hyp(LT(z, m)), pair(hit, win)))
    either = OR(actual_fail.f, competitor.f)
    denied = hyp(-either)
    impossible0 = decide(flag, absurd(actual_fail, proj(denied, 0), either), absurd(competitor, proj(denied, 1), either))
    second = intro_all(cell, intro(ch.f, decide(either, hyp(either), impossible0)))
    other = hyp(charge_for(y, c, z0, r))
    same = apply(distinct, split(other, 3)[1], hit)
    third = intro_all(prior, intros([other.f, ch.f], same))
    for f, pr in zip(premises[-3:], (first, second, third)):
        assert pr.f == f, (show(pr.f, 8), show(f, 8))
        main = cut(pr, main)
    # Export an explicit pointwise iff rather than a negated error event.
    a = V(570)
    test = -error(a, c, z)
    out = Bex(c, n, Bex(z, m, Ball(a, Y, test)))

    def found(lc, ans):
        def aux(lz, ok):
            bad = give(Bex(a, Y, -test), a, hyp(LT(a, Y)), hyp(-test))
            eqv = intro_all([(a, Y)], prove_by_contra(-test, bad, ok))
            return give(out, c, lc, give(Bex(z, m, Ball(a, Y, test)), z, lz, eqv))
        return get(ans, z, aux)
    return gens([*Codes, K], intros(hyps, get(main, c, found)))


if __name__ == '__main__':
    init_decoder(sys.argv[1])
    W.finish(solve())

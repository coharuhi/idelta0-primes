"""The selector agrees with its named question. Eliminate unrelated cases before rewriting."""
from section_objects import *
from advance import or1, or2
from bitappend import equiv


def role_proofs():
    norm, adj, derive = setup_normal()

    @cache
    def different(a, b):
        if a > b:
            h = hyp(EQ(role(a), role(b)))
            return prove_by_contra(h.f, flip(h), different(b, a))
        step = derive(suc(role(a)), role(b), pa(5, num(b - a - 1)))
        lt = lt_le(at(D.gt, role(a)), step)
        e = hyp(EQ(role(a), role(b)))
        return prove_by_contra(e.f, L(e, lt), pa(15, role(b)))
    return different


def cases_read(raw, i, test, different, key):
    def item(p, j):
        eq0, value = split(p)
        if i == j:
            assert value.f == test
            return value
        return absurd(trans(flip(key), eq0), different(i, j), test)

    def branch(f, j):
        if j == 25:
            return item(hyp(f), j)
        _, a, b = W.expr[f]
        return cases(hyp(f), item(hyp(a), j), branch(b, j + 1))
    return cut(raw, branch(raw.f, 0))


def write_arm(f, i, q, j=0):
    if j == 25:
        return pair(refl(role(i)), q)
    _, a, b = W.expr[f]
    return or1(pair(refl(role(i)), q), b) if i == j else or2(a, write_arm(b, i, q, j + 1))


def match(site, different, i, p, a, b, t, y):
    args = [p, role(i), a, b, t, y]
    Q = site.question()(*args)
    H = site.query(p, i, a, b, t, y)
    keys = test_keys()
    z, kind, j, k, l, v = keys

    def enter(pr, j, eqs):
        if j < 6:
            return get(pr, keys[j], lambda bound, pair0: enter(proj(pair0, 1), j + 1, eqs + [proj(pair0, 0)]))
        test = site.query(z, i, keys[2], k, l, v)
        got = cases_read(pr, i, test, different, eqs[1])
        for r, e in enumerate(eqs):
            if r == 1:
                continue
            f = got.f
            got = cut(e, cut(got, W.subst_lemma(keys[r], f, keys[r], args[r])))
        return got
    forward = enter(hyp(Q), 0, [])
    raw = site.raw(*args)
    back = introduce(Q, args, write_arm(raw, i, hyp(H)))
    return equiv(Q, H, forward, back)


def selection_vars():
    return vv(1305, 5)


def prove():
    fs = family_vars()
    site = Site(fs)
    diff = role_proofs()
    args = selection_vars()
    results = []
    for i in range(26):
        results.append(match(site, diff, i, *args))
        if i % 5 == 0:
            print('arm', i, W.total_lines, len(W.expr), flush=True)
    return gens([*fs, *args], pack(*results))


if __name__ == '__main__':
    run(prove)

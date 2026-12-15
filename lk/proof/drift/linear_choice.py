"""Each of the eight path codes reads the threshold of the corresponding translated mean."""
from linear_space import *
from select_question import role_proofs
from advance import or1, or2


def matching(site, diff, p, j, t, y, i):
    args = [p, num(i), W.Z, j, t, y]
    query = site.question()(*args)
    H = site.query(p, i, W.Z, j, t, y)
    raw = site.raw(*args)

    def eliminate(f, k):
        def choose0(w):
            e, h = split(hyp(w))
            return h if i == k else absurd(e, diff(i, k), H)
        if k == 7:
            return choose0(f)
        _, a, b = W.expr[f]
        return cases(hyp(f), choose0(a), eliminate(b, k + 1))

    def write(f, k):
        if k == 7:
            return pair(refl(num(i)), hyp(H))
        _, a, b = W.expr[f]
        return or1(pair(refl(num(i)), hyp(H)), b) if k == i else or2(a, write(b, k + 1))
    pr = peel(test_keys(), hyp(query), args)
    distinguish(pr.f, raw)
    return equiv(query, H, cut(pr, eliminate(raw, 0)), introduce(query, args, write(raw, 0)))


def prove():
    fs = family_vars()
    site = PathSite(fs)
    diff = role_proofs()
    args = vv(1684, 4)
    return gens([*fs, *args], pack(*(matching(site, diff, *args, i) for i in range(8))))


if __name__ == '__main__':
    run(prove)

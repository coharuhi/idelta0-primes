"""Supply the shared sibling, tree bounds and constant roots of three arbitrary tests."""
from twisted import *


def num(k):
    if k == 0:
        return W.Z
    if k == 1:
        return W.O
    return suc(num(k - 1))


def patch(i):
    def edit(a, b):
        if b == W.Z:
            return R(a, num(i))
        if b == W.O:
            return R(a, num(3))
        return R(a, b)
    return edit


def mask(n, z, X, t, x):
    def join(a, b):
        return add(mul(add(a, b), add(a, b)), a)
    return graph(n, lambda k: R(join(k, join(X, t)), num(3)), z, x)


def apply0(proofs):
    if not proofs:
        return None
    acc = proofs[-1]
    for v in reversed(proofs[:-1]):
        acc = pair(v, acc)
    return acc


def bind(assumptions, pr):
    for bound, test in reversed(assumptions):
        pr = intro_all([bound], intro(test.f, pr))
    return pr


def prove():
    h, b, u, r, n, c, word, L0, B, Q, rho = vv(2290, 11)
    Z, O = W.Z, W.O
    params = [*A.pars, h, b, u, r, n, c, word, L0, B]
    parts0 = []
    for i in range(3):
        fs, result = open0(at(expand.copy('twisted', patch(i)), *params), 15)
        if i:
            assert fs == required
        required = fs
        parts0.append(split(result, 8))
    dn, each = parts0[0][:2]
    base = [pr for group in parts0 for pr in group[2:5]]

    def val(i, k, z, X, t, v):
        f = at(parts0[i][2], k, z, X, t).f
        return W.sub(cut_bex(f), W.expr[f][1], v)
    k, z, y, X, t = vv(2111, 5)
    x, d = vv(2316, 2)
    lk, lz, lx, ly = [hyp(LT(a, b)) for a, b in [(k, L0), (z, n), (x, n), (y, n)]]
    point = hyp(mask(n, z, X, t, x))

    def leaf(i):
        v = V(2600 + 2 * i)
        hit = hyp(val(i, Z, z, X, t, v))
        raw = apply(at(parts0[i][5], z, X, t, x, v), lz, lx, point, hit)
        return intro_all([(v, B)], intro(hit.f, raw))
    leaves = gens([z, X, t, x], intros([lz.f, lx.f, point.f], apply0([leaf(i) for i in range(3)])))

    def flipmask(a, b):
        return EQ(a, d) if b == W.Z else R(a, b)
    perm = proj(proj(use(at(expand.copy('xormask', flipmask), n), dn), 0), 0)

    def step(ld, slot):
        def flip0(ly, changed):
            assumptions = []
            done = []
            for i in range(3):
                w, v, a = vv(2600 + 3 * i, 3)
                current = []
                for l, f, g in [(w, suc(k), z), (v, k, z), (a, k, y)]:
                    pr = hyp(val(i, f, g, X, t, l))
                    assumptions.append(((l, B), pr))
                    current.append(pr)
                local = at(parts0[i][7], k, d, z, y, X, t, v, a, w)
                done.append(apply(local, lk, ld, proj(slot, 1), lz, ly, changed, current[1], current[2], current[0]))
            common = intro_all([(X, rho), (t, Q)], bind(assumptions, apply0(done)))
            return give(Bex(y, n, common.f), y, ly, common)
        return get(inst(perm, z, lz), y, flip0)
    sibling = intro_all([(k, L0), (z, n)], get(inst(each, k, lk), d, step))

    def root(index, pr):
        if index < 3:
            label = V(2108 + index)

            def got(lp, data):
                conclusion = root(index + 1, [*pr, (label, data)])
                return give(Bex(label, suc(c), conclusion.f), label, lp, conclusion)
            return get(parts0[index][6], label, got)
        assumptions = []
        values = []
        characterize = []
        for i, (p, data) in enumerate(pr):
            v = V(2600 + i)
            flag = hyp(val(i, L0, Z, X, t, v))
            assumptions.append(((v, B), flag))
            values.append(apply(at(proj(data, 1), Z, X, t, v), proj(dn, 0), flag))
            characterize.append(proj(data, 0))
        constant = intro_all([(X, rho), (t, Q)], bind(assumptions, apply0(values)))
        return pack(*characterize, constant)
    result = pack(*base, proj(dn, 0), leaves, sibling, root(0, []))
    return gens([*params, Q, rho], intros(required, result))


if __name__ == '__main__':
    A.init0(sys.argv[1])
    W.finish(prove())

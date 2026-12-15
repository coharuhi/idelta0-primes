"""One pointwise inequality. The only shear correction is V=8gh−h²−4L, with L its lane diagonal."""
from pieces import *
from weighted_normal import setup_normal
import reuse


def inputs():
    variables = vv(1250, 52)
    blocks = [Signed(x, y) for x, y in zip(variables[::2], variables[1::2])]
    g = blocks[0]
    h, L = blocks[1:3], blocks[3:5]
    s, r, D = blocks[5:9], blocks[9:13], blocks[13:17]
    z, f = blocks[17:21], blocks[21:25]
    M, d = variables[-2:]
    return variables, g, h, L, s, r, D, z, f, M, d


def channel(i):
    # The source bit of the shear is r = i mod 2. The difference is in lane 1-r.
    return 1 - (i % 2)


def potential(g, h, L):
    return 8 * (g * h) - h.sq() - 4 * L


def signal(g, z):
    return 8 * (g * z)


def accounting(g, h, L, s, r, D, z, f, M, d):
    U = total([*z, *h])
    R = total(r)
    four = range(4)
    cost = nat(d) * (4 * nat(M) + 10 * nat(d))
    ds = total((g - u).sq() for u in s)
    df = total((g - u).sq() for u in f)
    J = total(u.sq() for u in z)
    motions = total(potential(g, h[channel(i)], L[channel(i)]) - potential(s[i], r[i], D[i]) for i in four)
    flips = total(signal(g, z[i]) - signal(f[i], -z[i]) for i in four)
    residual = 4 * (R.sq() - total(D)) + 2 * total(h[i].sq() - L[i] for i in range(2)) + 10 * (total(L) + J - U.sq())
    return 16 * ds + 2 * df + motions + flips + residual + cost - 2 * g.sq()


def prove():
    variables, g, h, L, s, r, D, z, f, M, d = inputs()
    U = total([*z, *h])
    R = total(r)
    host = reuse.copy('pieces')

    def law(i, *values):
        terms = [a for v in values for a in (v.p, v.m)]
        form = at(host, *terms, *([W.Z] * (12 - len(terms))))
        return split(form, 4)[i]
    residual = law(0, g, U, Signed(M, d))
    guards = []
    for _ in range(3):
        guards.append(-W.expr[residual.f][1])
        residual = use(residual, hyp(guards[-1]))
    costs = [residual, law(3, g, R)]
    for i in range(4):
        k = channel(i)
        costs.extend([law(1, g, s[i], h[k], r[i], L[k], D[i]), law(2, g, f[i], z[i])])
    print("summands", W.proofs, flush=True)
    # Keep both unsigned coordinates of U and R as individual operands during the final sum.
    _, _, balance = setup_normal()

    def exact(x):
        return balance(x.m, x.p, pa(15, W.Z))
    gh = total(g * h[channel(i)] for i in range(4))
    gz = total(g * w for w in z)
    gr = total(g * v for v in r)
    # These are the only places where whole sums enter linearly, outside their squares.
    costs.extend([scale(8, exact(gh + 2 * gz - 2 * (g * U))), scale(8, exact(g * R - gr))])
    print('linear', W.proofs, flush=True)
    _, _, balance = setup_normal([U.p, U.m, R.p, R.m])
    goal = accounting(g, h, L, s, r, D, z, f, M, d)
    result = balance(goal.m, goal.p, *costs)
    print('combined', W.proofs, flush=True)
    return gens(variables, intros(guards, result))


if __name__ == '__main__':
    sys.setrecursionlimit(10000)
    start(sys.argv[1])
    W.finish(prove())

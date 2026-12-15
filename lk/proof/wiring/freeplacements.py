"""Install the list slots for pass one and the mixed-radix slots for both passes."""
from wired import *
import wired as D0, bitblocks as BB
from functools import cache


def start(path):
    D0.init4(path)
    BB.declare()
    global h, B, U, m, K, Z, O, M, N, J, Q, n, w, s, cur, params, limit, context, u, q, r
    h, B, U, m, K, Z, O = A.h, A.B, A.U, A.m, A.K, W.Z, W.O
    M, N, J, Q = C.params
    n, w, s, cur = C0.n, C0.w, C0.s, C0.cur
    params = C0.params
    limit = C0.limit
    context = B0.context
    u = BB.u
    q, r = D0.q, D0.r


def position0(g, key, vs):
    for k, i in zip(key, vs):
        g = W.sub(g, k, i)
    return g


def build():
    newframe = vv(3110, 4)
    code = V(3114)
    y = V(3071)
    orig = reuse.copy('slotlaws')

    def needs(k):
        return [W.sub(f, BB.total, k) for f in BB.required]
    basis = needs(n)

    def mixed(k):
        return split(apply(at(proj(at(orig, *A.pars), 1), *BB.params[4:-1], k), *map(hyp, needs(k))), 3)
    output = mixed(n)
    i, j, d = vv(3080, 3)
    li, lj, ld = hyp(LT(i, n)), hyp(LT(j, n)), hyp(LT(d, u))
    offered = get(inst(output[0], i, li), d, lambda ld, data: give(Bex(d, u, AND(Y.dy(d), BB.place(i, d))), d, ld, data))
    found = intro_all([(i, n)], offered)
    unique = intro_all([(i, n), (j, n), (d, u)], many(output[2], (i, li), (j, lj), (d, ld)))

    def side(early):
        def patch(a, b):
            try:
                op, args = parts(a)
            except (AssertionError, ValueError, IndexError):
                return R(a, b)
            if op == 9 and len(args) == 1:
                return BB.place(args[0], b)
            if op == 4 and len(args) == 1:
                if early:
                    return position0(read(code, args[0], b), A.pars, newframe)
                return BB.place(args[0], b)
            return R(a, b)
        # Keep the new physical and coarse frame parameters free through all
        # of the preceding proof. They are identified only by instantiation.
        def rename(j):
            return j + 2200 if 1200 <= j <= 1203 else j
        src = expand.copy('freewire', patch, rename)
        args = [*A.pars, q, N if early else u, *params[6:], u, y, *context]
        guards, result = open0(at(src, *args), 20)
        if early:
            tape = at(proj(at(orig, *newframe), 0), code, limit, N)
            first, pr = open0(tape, 8)
            start = split(proj(pr, 1), 3)
        else:
            start = mixed(limit)
            first = needs(limit)[-1:]
        for j, g in [*zip(range(12, 15), start), (16, hyp(basis[8])), (17, found), (18, unique)]:
            if guards[j] != g.f:
                raise ValueError((j, show(guards[j]), show(g.f)))
            result = cut(g, result)
        if early:
            result = gens([*newframe, code, N], intros(first, result))
        else:
            result = intro(first[0], result)
        return guards[:12] + [guards[15], guards[19]], result
    hs1, f = side(True)
    hs2, g = side(False)
    assert hs1 == hs2
    result = pair(f, g)
    args = [*A.pars, q, *params[6:], *BB.params[4:-1], y, *context]
    return gens(args, intros([*hs1, *basis[4:]], result))


if __name__ == '__main__':
    start(sys.argv[1])
    W.finish(build())

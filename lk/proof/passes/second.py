"""Specialize the first output predicate using an independently fixed second hard bit."""
from portable import *
import projected as U2, firststep as F
from common_anchor import unpack_pair
from price import alphabet


def boot(path):
    U2.setup(path)
    configure()
    F.front()
    global g, arith, coarse, current, physical, code, n, Q, q, J, width, r, c, outer, layout, params, design, hard, amount, tape
    g = vv(2919, 24)
    arith = g[:11]
    J, tape, design, amount = g[11:15]
    coarse = g[15:22]
    c, n = g[22:]
    current = V(3202)
    Q = alphabet(J)
    width = rows(J)
    q = suc(arith[-2])
    r = up(q, 5)
    physical = [position0(f, F.arith, arith) for f in F.physical]
    params = [*physical, q, J, Q, n, tape, design, current, *coarse]
    layout = [*physical, n, Q, J, design, suc(up(q, 8)), amount, *coarse, up(q, 2), tape]
    outer = [*layout, *arith, current]
    tmp = F.outer
    F.outer = outer
    hard = F.choose_hard()
    F.outer = tmp
    assert not W.masks[abs(hard)] & W.masks[current]


def promote(f):
    return position0(f, U2.params, params)


def mask0(i, x, t):
    return promote(U2.transform(scatter(PP.write_pair(U2.q, t, x), i)))


def output(hard):
    @cache
    def inject(f):
        if f < 0:
            return -inject(-f)
        if not W.masks[f]:
            return f
        op, *xs = W.expr[f]
        if op == 'v':
            return f
        if op == 'R':
            return replace(*xs)
        return W.syntax(op, *map(inject, xs))
    replace = insert_hard(hard)
    ys = vv(2944, 5)
    expr = inject(promote(U2.tag(*ys)))
    assert not W.masks[abs(expr)] & W.masks[current]
    v, i, t = vv(2949, 3)
    mask = mask0(v, i, t)

    @cache
    def mapper(a, b):
        if b == W.Z:
            try:
                op, args = parts(a)
            except (AssertionError, ValueError, IndexError):
                return R(a, b)
            if op == 11 and len(args) == 5:
                return position0(expr, ys, args)
        if b == suc(current):
            try:
                j, p = unpack_pair(a)
                x, d = unpack_pair(p)
            except (AssertionError, ValueError, IndexError):
                return R(a, b)
            return position0(mask, [v, i, t], [j, x, d])
        return R(a, b)
    return mapper


def install(host):
    data = output(hard)
    theorem = host('portable', data)
    seed = host('joined', data)
    e = V(3180)
    pr = use(at(theorem, e), seed)
    if host is load_goal:
        return hyp(All([*g, e], pr.f))
    return gens([*g, e], pr)


def writegoal(f, name):
    with open(name, 'w') as stream:
        index = {}

        def export(f):
            if f < 0:
                return -export(-f)
            if f not in index:
                op, *xs = W.expr[f]
                fields = xs if op == 'v' else list(map(export, xs))
                index[f] = len(index) + 1
                print(op, *fields, file=stream)
            return index[f]
        print('goal', export(f), file=stream)


if __name__ == '__main__':
    boot(sys.argv[1])
    target = install(load_goal if len(sys.argv) > 3 else expand.copy)
    writegoal(target.f, sys.argv[2])
    if len(sys.argv) == 3:
        W.finish(target)

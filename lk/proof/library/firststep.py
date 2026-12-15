"""Install the diagonal bit and connect the first row estimate."""
from forest import *
from indexed import cut_bex
import forest as FT, supply
from price import alphabet, rep, up, rows
from seedcost import power6
from pathlib import Path
from collections import Counter


def front():
    global h, b, u, r, q, R0, M0, A0, arith, layout, pre, s0, c, y, context, N, code, y0, y1, small, extra, common, tl, hi, wide, treebase, outer, params, physical, seedargs, clock
    global J, current, coarse, word, amount, d, field, base0
    A0, t, h, b, u, r, m0, m1, m2, p, d = arith = vv(2875, 11)
    J, s0, word, amount, current = vv(2886, 5)
    coarse = vv(2891, 7)
    c, y, *context = vv(2898, 6)
    code, y0, y1 = vv(2904, 3)
    tl = vv(2907, 3)
    q = suc(p)
    R0 = up(q, 5)
    M0 = mul(R0, q)
    hi = alphabet(rep(W.O, 20))
    wide = mul(hi, J)
    N = power6(up(M0, 20))

    def grow(base0, tall):
        h, b, u, r = base0
        return [twice(h) if tall else h, mul(b, b), up(u, 2 if tall else 1), add(mul(b, r), r)]
    base0 = [h, b, u, r]
    physical = base0
    for _ in range(20):
        physical = grow(physical, False)
    treebase = physical
    for _ in range(23):
        treebase = grow(treebase, True)
    layout = [*physical, rows(J), hi, J, word, suc(up(h, 8)), amount, *coarse, up(h, 2), s0]
    outer = [*layout, *arith, current]
    seedargs = [*base0, q, J, c, s0, word, current, *coarse, y, *context]
    clock = [wide, W.O, N, c, *tl]
    params = [*arith, J, s0, word, amount, current, *coarse, c, y, *context]


def load_goal(name, atom=R, rename=lambda k: k):
    nodes = [0]

    def ref(i):
        return nodes[i] if i > 0 else -nodes[-i]
    for line in open('certs/' + name + '.goal'):
        op, *fields = line.split()
        xs = list(map(int, fields))
        if op == 'goal':
            return hyp(ref(xs[0]))
        if op == 'v':
            v = V(rename(xs[0]))
        elif op == 'R':
            v = atom(*map(ref, xs))
        else:
            v = W.syntax(op, *map(ref, xs))
        nodes.append(v)


def choose_hard():
    univ = at(load_goal('flipped'), *outer)
    gs, body = open0(univ, 27)
    fs, goal = open0(at(body, *clock), 14)
    found = []

    @cache
    def see(z):
        if z < 0:
            return see(-z)
        op, *xs = W.expr[z]
        if op == 'v':
            return
        if op == 'E' and xs[0] == V(182):
            inner = cut_bex(z)
            if W.expr[inner][:2] == ('E', V(183)):
                left = -W.expr[-cut_bex(inner)][1]
                if W.expr[left][:2] == ('=', V(2645)):
                    found.append(z)
        for t in xs:
            see(t)
    see(fs[11])
    assert len(found) == 1
    return found[0]


def colname(i):
    if 2600 <= i <= 2606:
        return i + 810
    if 3410 <= i <= 3416:
        return i - 810
    return i


def insert_hard(hard0):
    @cache
    def mapper(a, b):
        if b == W.Z:
            try:
                op, args = parts(a)
            except (ValueError, AssertionError, IndexError):
                return R(a, b)
            if op == 6 and len(args) == 1:
                return W.sub(hard0, V(2645), args[0])
        return R(a, b)
    return mapper


def masks():
    args = [*physical, M0, N, J, hi, rows(J), s0, word, current]

    def adjust(f):
        for v, a in zip(C0.params, args):
            f = W.sub(f, v, a)
        f = W.sub(W.sub(f, V(3114), code), V(3090), q)
        return position0(f, FT.control, treebase)
    z, i, a = vv(2910, 3)
    strip0 = adjust(FT.transform(strip(z, i)))
    field0 = adjust(FT.transform(act(z, i, a)))
    return z, i, a, strip0, field0


def fill(clauses):
    trees = []
    for i in range(3):
        value = at(clauses[3 * i], *vv(2914, 4))
        trees.append(W.sub(cut_bex(value.f), V(1560), V(2918)))
    z, i, a, strip0, field0 = masks()

    @cache
    def mapper(k, b):
        try:
            op, args = parts(k)
        except (ValueError, AssertionError, IndexError):
            return R(k, b)
        if op in (0, 1, 2) and len(args) == 4:
            return position0(trees[op], vv(2914, 5), [*args, b])
        if b == W.Z:
            if op in (63, 64) and len(args) == 2:
                return W.sub(W.sub(strip0, z, args[0]), i, mul(q, args[1]) if op == 63 else args[1])
            if op == 5 and len(args) == 3:
                return position0(field0, [z, i, a], args)
        return R(k, b)
    return mapper


def difference(f, g):
    if f == g:
        return
    op, *xs = W.expr[abs(f)]
    op1, *ys = W.expr[abs(g)]
    if f * g < 0 or op != op1 or op == 'v':
        raise ValueError((show(f, 5), show(g, 5)))
    for a, b in zip(xs, ys):
        difference(a, b)


def check_leaf(leaf, g):
    z = V(2112)
    lz = hyp(LT(z, N))
    target = W.expr[-g][2]
    target = W.expr[-target][2]
    for v in [y, *context]:
        target = W.sub(cut_bex(target), W.expr[target][1], v)
    found = inst(leaf, z, lz).f
    difference(target, found)


def setup0(path):
    start(path)
    configure()
    front()

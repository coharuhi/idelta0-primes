"""Generate one literal LK derivation, with the recursive interval graph inlined.

The output has no extra declarations or inference rules.  Use check.py on
the .goal and .lk files, independently of this writer and the template code.
"""
import argparse
from functools import cache
from pathlib import Path
import sys
import inst
import literal
import write as W


def unpair(x):
    op, s, a = W.expr[x]
    prod, u, v = W.expr[s]
    add, t, b = W.expr[u]
    if (op, prod, add, u, a) != ('+', '*', '+', v, t):
        raise ValueError('bad predicate address')
    return a, b


def template(name, weight, params, graphs, rename=None, *, directory=None):
    @cache
    def atom(address, value):
        tag, rest = unpair(address)
        xs = []
        while rest != W.Z:
            x, rest = unpair(rest)
            xs.append(x)
        if tag == W.Z:
            return weight(*xs, value)
        key = 0
        while tag != W.Z:
            op, tag, unit = W.expr[tag]
            if op != '+' or unit != W.O:
                raise ValueError('bad predicate tag')
            key += 1
        if xs[:5] != params:
            raise ValueError('unexpected parameter list')
        return graphs[key](*xs[5:], value)

    return inst.copy(name, atom, rename, directory=directory)


def premises(p, n=9):
    hs = []
    for _ in range(n):
        h = -W.expr[p.f][1]
        hs.append(h)
        p = W.use(p, W.hyp(h))
    return hs, p


def relation(inv, var):
    """Abstract the three arguments of the first graph in an invariant."""
    total = -W.expr[-W.expr[inv][2]][1]
    _, s, times = W.expr[-total]
    _, t, exists = W.expr[times]
    _, v, bounded = W.expr[-exists]
    f = -W.expr[-bounded][2]
    args = list(map(var, (3980, 3981, 3982)))
    for x, y in zip([s,t,v], args):
        f = W.sub(f, x, y)

    @cache
    def graph(a, b, c):
        return W.sub(W.sub(W.sub(f, args[0], a), args[1], b), args[2], c)

    return graph


def prove(depth, weight, rename=lambda x: x):
    def var(i):
        return W.V(rename(i))

    h, B, U, b, K = params = list(map(var, (480,500,481,482,534)))
    N = var(537)
    gamma, start = premises(W.at(template('seed', weight, params, {}, rename), *params))
    initial = relation(start.f, var)
    powers = [h]
    for _ in range(depth):
        powers.append(W.mul(powers[-1], powers[-1]))

    def apply(name, graphs, *terms, local=None):
        p = template(name, weight, params, graphs, local or rename)
        return W.at(p, *params, *terms)

    steps = 0

    def join(d, graph, length, cap):
        nonlocal steps
        if d == 0:
            # Only the immediately enclosing start and value are passed
            # to a child. Time has a separate name. Alternate two banks.
            base = 3100 + 6*(steps % 2)
            names = dict(zip([2998,2999,3000,3001,3003,3800],range(base,base+6)))
            steps += 1
            q = apply('grow', {1:graph}, length, cap, local=lambda x: rename(names.get(x,x)))
            hs, step = premises(q)
            if hs != gamma:
                raise ValueError('growth premises')
            return step, relation(W.expr[step.f][2], var)
        factor = powers[d-1]
        left, mid = join(d-1, graph, length, cap)
        right, last = join(d-1, mid, W.mul(factor,length), W.mul(factor,cap))
        rule = apply('compose', {1:graph,2:graph,3:mid,4:last}, length, cap, factor)
        return W.apply(rule, left, right), last

    rule, final = join(depth, initial, W.O, K)
    top = powers[-1]
    done = W.apply(apply('seal', {1:initial,2:initial,4:final}, top), start, rule)
    cut = apply('clip', {1:final}, top, W.mul(top,K), N)
    hs, result = premises(cut)
    if hs != gamma:
        raise ValueError('clipping premises')
    return W.gens([h,B,U,b,N,K], W.intros(gamma, W.use(result,done)))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path)
    parser.add_argument('--depth', type=int, default=0, choices=range(43))
    parser.add_argument('--arithmetic', action='store_true')
    args = parser.parse_args()
    if args.output.suffix != '.lk':
        parser.error('output must end in .lk')
    if args.output.exists() or args.output.with_suffix('.goal').exists():
        parser.error('choose a new output path')
    sys.setrecursionlimit(100000)
    W.run(str(args.output))
    literal.install()
    def unit(i, v):
        return W.AND(W.IF(W.EQ(i,W.Z), W.EQ(v,W.O)), W.IF(-W.EQ(i,W.Z), W.EQ(v,W.Z)))
    weight = unit if args.arithmetic else W.R
    W.finish(prove(args.depth,weight))
    print(W.total_lines, 'primitive inferences')


if __name__ == '__main__':
    main()

"""Interpret an LK program under bounded predicate substitution.

All numerical, syntax and proof registers contain references to previously
emitted lines. A substituted atom may be compound. In that case the writer
must derive its identity and equality sequents by primitive steps.
"""
from functools import cache
import write as W
from .match import Match, transfer
from .seek import Derivation, SYNTAX


def transport(x, s, t, f):
    p = W.subst_lemma(x, f, s, t)
    old, eq = W.sub(f, x, s), W.EQ(s, t)
    n = W.weak(p, {eq, old}).n
    return W.line('w', n, -eq) if old == eq else n


@cache
def read(path):
    return Derivation(path, 0).blocks


def prove(path, depth, weight, rename, aux=None):
    blocks = read(path)
    common = [None]

    def var(i):
        return W.V(rename(i))

    def apply(name, scalars=(), ports=(), inputs=()):
        local = [None]

        def resolve(i):
            if i < 0:
                return -resolve(-i)
            return local[i - 100000] if i > 100000 else common[i]

        for op, args in blocks[name].code[1:]:
            if op == 'arg':
                value = scalars[args[0]]
            elif op == 'input':
                value = inputs[args[0] - 1]
            elif op == 'take':
                value = ports[args[0] - 1][args[1]]
            elif op == 'v':
                value = var(*args)
            elif op == 'pa':
                value = W.line('pa', args[0], *map(resolve, args[1:]))
            else:
                xs = map(resolve, args)
                if op == 'R':
                    value = weight(*xs)
                elif op in SYNTAX:
                    value = W.syntax(op, *xs)
                elif op == 'id':
                    f, = xs
                    value = W.identity(f) if aux is None else Match((f, f), aux).emit()
                elif op == 'eq':
                    value = transport(*xs) if aux is None else transfer(aux, *xs).emit()
                else:
                    value = W.line(op, *xs)
            if value is None:
                raise ValueError('reading an uninitialized register')
            (common if name == 'common' else local).append(value)
        if name != 'common':
            step, goal, *bank = [resolve(j) if j else None for j in blocks[name].outputs]
            return step, goal, bank

    apply('common')
    initial, _, first = apply('seed')
    powers = [var(480)]
    for _ in range(depth):
        powers.append(W.mul(powers[-1], powers[-1]))

    def join(d, index, state, length, cap):
        if not d:
            which = 'odd' if index % 2 else 'even'
            step, _, last = apply(which, (length, cap), (state,))
            return step, last
        factor = powers[d - 1]
        left, mid = join(d - 1, index, state, length, cap)
        right, last = join(d - 1, index + (1 << (d - 1)), mid,
                           W.mul(factor, length), W.mul(factor, cap))
        step, _, _ = apply('pair', (length, cap, factor), (state, mid, last), (left, right))
        return step, last

    proof, last = join(depth, 0, first, W.O, var(534))
    n, goal, _ = apply('end', (None, None, powers[-1]), (first, last), (initial, proof))
    return W.fact(goal, n)

"""Access a formula of the original proof at arbitrary literal depth.

The temporary J entry is a cursor into a chain of ordinary formulas. It is
never printed as an inference or given to the primitive checker.
"""
from functools import cache
import write as W
from . import graph
from .digits import Digits
from .measure import DEPTH, shape


class Layout:
    def __init__(self, names, count):
        self.names = names
        self.count = count
        self.local = names.local[:9]
        self.e = self.local[-1]
        # Count the operations before reaching the immediate child. Each
        # wrapping layer adds this many on the left and the rest on the right.
        target = W.R(W.Z, W.Z)
        reads = set()
        skel = graph.layer(self.local, names.banks(1)[0], *([W.O] * 7), target, reads)

        def locate(i):
            if abs(i) == target:
                return 0
            op, *xs = W.expr[abs(i)]
            if op == 'E':
                return locate(xs[1])
            if op == '|':
                a, b = xs
                left = locate(a)
                if left is not None:
                    return left
                right = locate(b)
                if right is not None:
                    return self.size(a) + right
            return None

        base = graph.seed(W.O, W.O, W.O, target)
        self.seed_prefix = locate(base)
        self.clip_prefix = locate(graph.clip(self.e, W.O, W.O, W.O, target))
        self.before = self.clip_prefix + self.seed_prefix
        self.prefix = locate(skel)
        self.suffix = count.layer - self.prefix
        self.initial = self.size(graph.seed(W.O, W.O, W.O, target)) - 1

        self.digits = Digits(self, skel, reads)

    @cache
    def level(self, i):
        op, *xs = W.expr[abs(i)]
        if op in DEPTH:
            return 1 + self.level(xs[-1])
        if op == '|':
            return max(map(self.level, xs))
        if op == 'E':
            return self.level(xs[1])
        return 0

    @cache
    def size(self, i):
        op, *xs = W.expr[abs(i)]
        if op in DEPTH:
            return self.count.extra[op] + self.size(xs[-1])
        if op == 'J':
            tag, n, g = xs
            return n * self.count.layer + self.initial + self.size(W.expr[g][-1])
        return shape(op, [self.size(x) for x in xs] if op in ('|', 'E') else ())

    @cache
    def stage(self, tag, n, g):
        """A negative ID represents the conjunction at the top of J."""
        node = len(W.expr)
        W.expr.append(('J', tag, n, g))
        W.masks.append(W.masks[g] | W.masks[self.e])
        return -node

    @cache
    def open(self, i):
        op, *xs = W.expr[i]
        if op in DEPTH:
            h, B, U, b, N, t, v, x, r, f = xs
            inner = self.stage(op, 1 << self.count.depths[op], i)
            return W.expr[graph.clip(self.e, N, t, v, inner)]
        if op != 'J':
            return W.expr[i]
        tag, n, g = xs
        _, h, B, U, b, N, t, v, x, r, f = W.expr[g]
        depth = self.count.depths[tag]
        banks = self.names.banks(self.level(g))
        bank = banks[(n - 1) % 2]
        s, val = (W.Z, v) if n == 1 << depth else banks[n % 2][-2:]
        if n > 1:
            inner = self.stage(tag, n - 1, g)
        else:
            start, u = bank[-2:]
            weight = W.sub(W.sub(f, x, start), r, u)
            inner = graph.seed(start, u, self.e, weight)
        L = graph.length_at(h, depth, n - 1)
        result = graph.layer(self.local, bank, h, B, U, b, L, s, val, inner)
        return W.expr[-result]

    def descend(self, forms, index, end):
        """Skip a run of layers in one division, independent of its length."""
        node = W.expr[abs(forms[0])]
        if node[0] != 'J':
            return forms, end
        n = node[2]
        skip = min(n - 1, (index - 1 - (end - self.size(forms[0]))) // self.prefix,
                   (end - index) // self.suffix)
        if skip <= 0:
            return forms, end

        def inside(i):
            op, tag, k, g = W.expr[abs(i)]
            if op != 'J' or k != n:
                raise ValueError('incompatible formula cursors')
            # The child occurs in the antecedent of the addition step.
            node = self.stage(tag, k - skip, g)
            return -node if (i > 0) ^ (skip % 2 == 1) else node

        return tuple(map(inside, forms)), end - skip * self.suffix

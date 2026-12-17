"""Write the numbered proof as ordinary check.py input, one line at a time.

The lengths in the original proof make a complete physical run impractical.
The writer keeps no table indexed by the number of expanded inferences or
layers. All addresses in the emitted proof are arbitrary precision integers.
"""
import argparse
from contextlib import contextmanager
from pathlib import Path
import sys
import expand
import literal
import write as W
from . import graph
from .access import Application, REFS, Template
from .inspect_lk import arguments
from .layout import Layout
from .match import Match, transfer
from .measure import Count, DEPTH, SIZES


def signed(table, i):
    return table[i] if i > 0 else -table[-i]


def products_before(n):
    """Number of set bits in the integers 0 through n-1.

    Below a power of two, each bit is set half the time. In the tail,
    remove the new leading bit and repeat on a shorter interval.
    """
    if n < 0:
        raise ValueError('negative layer count')
    total = 0
    while n:
        d = n.bit_length() - 1
        power = 1 << d
        n -= power
        total += d * power // 2 + n
    return total


class Output:
    def __init__(self, out):
        self.out = out
        self.syntax = self.steps = 0
        from .share import Book
        self.book = Book()
        self.theorems = {}

    def declare(self, *row):
        print(*row, file=self.out)
        self.syntax += 1
        return self.syntax

    def infer(self, *row):
        print(*row, file=self.out)
        self.steps += 1
        return self.steps


class Printer:
    """One local use of the program. The outside proof keeps just its root."""

    def __init__(self, dest, layout):
        self.dest = dest
        self.layout = layout
        self.memo = {}
        self.templates = {}
        # Syntax IDs in W.expr can be recycled at batch boundaries. Use
        # exact structural keys for chains that survive those boundaries.
        from .share import Book
        self.keys = Book()
        self.numbers = {}
        self.chains = {}

    def emit(self, i):
        if isinstance(i, Template):
            return self.template(i.number)
        if i < 0:
            return -self.emit(-i)
        if i not in self.memo:
            op, *args = W.expr[i]
            if op in DEPTH:
                tag, *children = self.layout.open(i)
                k = self.dest.declare(tag, *map(self.emit, children))
            elif op == 'J':
                # stage() returns a negative reference to a conjunction.
                k = -self.interval(*args)
            elif op == 'v':
                k = self.dest.declare('v', *args)
            else:
                k = self.dest.declare(op, *map(self.emit, args))
            self.memo[i] = k
        return self.memo[i]

    def tape(self, bank, other, params, final):
        """Compile a one-layer syntax stencil with two sockets, L and child.

        Static subexpressions are printed once. What remains is exactly a
        finite list of ordinary declarations referring to earlier addresses.
        """
        _, h, B, U, b, N, t, v, *_ = W.expr[params]
        s, val = (W.Z, v) if final else other[-2:]

        def hole():
            j = len(W.expr)
            W.expr.append(('socket', j))
            W.masks.append(0)
            return j

        L, child = hole(), hole()
        root = graph.layer(self.layout.local, bank, h, B, U, b, L, s, val, child)
        registers = {L: 1, child: 2}
        instructions = []
        dependent = {L: True, child: True}

        def depends(i):
            if i not in dependent:
                tag, *args = W.expr[i]
                dependent[i] = tag != 'v' and any(depends(abs(a)) for a in args)
            return dependent[i]

        def place(i):
            if i < 0:
                return -place(-i)
            if i in registers:
                return registers[i]
            op, *args = W.expr[i]
            if not depends(i):
                row = (None, self.emit(i))
            else:
                row = (op, *map(place, args))
            instructions.append(row)
            registers[i] = len(instructions) + 2
            return registers[i]

        top = place(root)

        def apply(length, inner):
            table = [0, length, inner]
            for tag, *refs in instructions:
                if tag is None:
                    table.append(refs[0])
                else:
                    table.append(self.dest.declare(tag, *(signed(table, x) for x in refs)))
            return signed(table, top)

        if top != -len(instructions) - 2:
            raise ValueError('the layer conjunction must be declared last')
        return apply, sum(tag is not None for tag, *_ in instructions)

    def interval(self, tag, n, g):
        """Locate a prefix of an already declared interval by its length."""
        d = self.layout.count.depths[tag]
        if not 1 <= n <= 1 << d or W.expr[g][0] != tag:
            raise ValueError('invalid layer request')
        key = self.keys.number(g, self.numbers)
        if key not in self.chains:
            self.chains[key] = self.chain(g, d)
        base, width = self.chains[key]
        return -(base + n * width + products_before(n))

    def chain(self, g, d):
        """Declare a chain once, without storing an address per layer."""
        _, h, B, U, b, N, t, v, x, r, f = W.expr[g]
        banks = self.layout.names.banks(self.layout.level(g))
        start, u = banks[0][-2:]
        inner = self.emit(graph.seed(start, u, self.layout.e, W.sub(W.sub(f, x, start), r, u)))
        scale = list(map(self.emit, graph.powers(h, d)))
        one = self.emit(W.O)
        # Compile all three shapes before starting the contiguous range.
        # Static terms and formulas can have arbitrary sizes. The part
        # using the length or the preceding layer has a fixed size.
        layers = 1 << d
        shapes = [(0, False), (1, False), ((layers - 1) % 2, True)]
        programs = [self.tape(banks[k], banks[1 - k], g, final) for k, final in shapes]
        (width,) = {count for _, count in programs}
        base = self.dest.syntax
        for j in range(layers):
            length = one
            for k in reversed(range(d)):
                if j & (1 << k):
                    length = self.dest.declare('*', scale[k], length)
            apply, _ = programs[2 if j + 1 == layers else j % 2]
            inner = apply(length, inner)
        if inner != -(base + layers * width + products_before(layers)):
            raise ValueError('unexpected chain size')
        return base, width

    def template(self, i):
        if i < 0:
            return -self.template(-i)
        if i in self.templates:
            return self.templates[i]
        # All substitutions for the weight letter occur in the fixed
        # prefix. All remaining declarations occupy one consecutive range.
        return self.base + i - self.prefix

    def syntax(self, app):
        p = app.program
        self.prefix = p.blocks['common'].size[0]
        for j in range(1, self.prefix + 1):
            tag, *xs = p.line(0, j)
            if tag in ('R', 'v'):
                self.templates[j] = self.emit(app.resolve(j))
            else:
                self.templates[j] = self.dest.declare(tag, *map(self.template, xs))
        self.base = self.dest.syntax
        for j in range(self.prefix + 1, p.total[0] + 1):
            tag, *xs = p.line(0, j)
            if tag in ('R', 'v'):
                raise ValueError('variable or predicate outside the shared prefix')
            self.dest.declare(tag, *map(self.template, xs))

    @contextmanager
    def temporary(self):
        # A lookup constructs only the formulas on its path. Recycle those
        # IDs, including every cache that could hold one, after a batch.
        first = len(W.expr)
        try:
            yield
        finally:
            self.memo.clear()
            self.numbers.clear()
            for row in W.expr[first:]:
                W.names.pop(row, None)
            del W.expr[first:]
            del W.masks[first:]
            W.sub.cache_clear()
            for f in (Layout.size, Layout.level, Layout.open, Layout.stage, Application.resolve):
                f.cache_clear()

    def write(self, line, count, app=None):
        start = self.dest.steps

        def segment(lo, hi):
            for first in range(lo, hi + 1, 1024):
                with self.temporary():
                    for j in range(first, min(first + 1024, hi + 1)):
                        op, *xs = line(j)
                        k = REFS.get(op, 0)
                        args = [start + i for i in xs[:k]]
                        if op == 'pa':
                            args.append(xs[0])
                            k += 1
                        self.dest.infer(op, *args, *map(self.emit, xs[k:]))

        if app is None or not app.shared:
            segment(1, count)
        else:
            # A shared fragment stores syntax references. Keep them alive
            # for the entire fragment, even across many temporary batches.
            first = 1
            for k, end in enumerate(app.ends):
                segment(first, app.count.leaves[k] + app.shift(k) - 1)
                with self.temporary():
                    plan = app.plan(k)
                    segment(end - plan.top + 1, end)
                    app.cached = (None, None)
                first = end + 1
            segment(first, app.head)
            with self.temporary():
                app.plan(-1)
                segment(app.head + 1, count)
                app.cached = (None, None)
        if self.dest.steps != start + count:
            raise ValueError('wrong number of emitted instructions')
        return self.dest.steps

    def specialize(self, app, earlier):
        """Use an earlier proof closed over the six numerical arguments."""
        from .share import Shared
        goal, binders, proof = app.ending()
        plan = Shared(self.layout, proof, self.dest.book, self.dest.steps)
        premise = self.write(plan.line, plan.top)
        for row in binders:
            premise = self.dest.infer('ex', premise, *map(self.emit, row))
        return self.dest.infer('cut', earlier, premise, self.emit(goal))

    def translate(self, op, xs, share, source_args):
        if op in DEPTH:
            return self.emit(W.syntax(op, *xs))
        if op in SIZES:
            app = Application(self.layout, SIZES[op], xs)
            if share:
                # The original syntax table survives every keep command.
                # Keep the two formal places and signed weight reference.
                # Renaming of local variables is fixed for the whole file.
                key = (op, *source_args[-3:])
                if key in self.dest.theorems:
                    return self.specialize(app, self.dest.theorems[key])
                app.share(self.dest.book, self.dest.steps)
                self.dest.theorems[key] = self.dest.steps + app.offset(app.program.root)
            self.syntax(app)
            app.ending()
            return self.write(app.line, app.total, app)
        aux = self.layout.names.aux
        if op == 'eq':
            proof = transfer(aux, *xs)
        elif op == 'id':
            proof = Match((xs[0], xs[0]), aux)
        else:
            raise ValueError(op)
        proof.open = self.layout.open
        if share:
            from .share import Shared
            plan = Shared(self.layout, proof, self.dest.book, self.dest.steps)
            return self.write(plan.line, plan.top)
        n = self.layout.size(xs[-1])

        def at(j):
            return proof.seek(j, n, self.layout.size, self.layout.descend)

        return self.write(at, n)


def stream(program, source, out, depths=DEPTH, share=False):
    """The entire proof in absolute numbering. No size cap or scaled default."""
    offsets, _, used = expand.index_source(source)
    W.run('/dev/null')
    literal.install()
    count = Count(program, depths)
    dest = Output(out)
    nodes, steps = [0], [0]
    special = bytearray([0])

    def translate(op, args):
        W.out.close()
        W.run('/dev/null')
        for f in (Layout.size, Layout.level, Layout.open, Layout.stage,
                  Application.resolve, Application.ending):
            f.cache_clear()
        names = expand.Extractor(used, depths, program, True)
        # Allocate the banks once per slice, outside any temporary scope.
        for j in range(1, len(names.spare) // 4 + 1):
            names.registers(j)
        layout = Layout(names, count)
        xs = arguments(source, offsets, args)
        return Printer(dest, layout).translate(op, xs, share, args)

    with source.open(encoding='ascii') as src:
        for line in src:
            op, *args = line.split()
            xs = list(map(int, args))
            if op in expand.SYNTAX:
                special.append(int(op in DEPTH))
                if op in DEPTH:
                    nodes.append(translate(op, xs))
                else:
                    row = xs if op == 'v' else [signed(nodes, x) for x in xs]
                    nodes.append(dest.declare(op, *row))
            elif op == 'keep':
                steps = [0] + [steps[j] for j in xs]
            elif op == 'end':
                if next(src, None) is not None:
                    raise ValueError('trailing proof data')
                print('end', steps[xs[0]], file=out)
                W.out.close()
                return dest.steps
            elif op in SIZES or (op in ('eq', 'id') and special[abs(xs[-1])]):
                steps.append(translate(op, xs))
            else:
                k = REFS.get(op, 0)
                data = [steps[i] for i in xs[:k]]
                if op == 'pa':
                    data.append(xs[0])
                    k += 1
                steps.append(dest.infer(op, *data, *(signed(nodes, i) for i in xs[k:])))
    raise ValueError('missing end')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('program', type=Path)
    parser.add_argument('source', type=Path)
    parser.add_argument('--share', action='store_true', help='reuse matched proofs and interval cores across calls')
    options = parser.parse_args()
    sys.setrecursionlimit(100000)
    stream(options.program, options.source, sys.stdout, share=options.share)

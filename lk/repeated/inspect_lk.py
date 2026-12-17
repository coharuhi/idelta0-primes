"""Look up an inference of the numbered LK proof without expanding the file.

Use --at for a one-based address. With --use, addresses are relative to the
start of the selected application and negative offsets count from its end.
Each formula operand is itself an address. The --path option follows syntax
children from left to right with 0 and 1, ignoring the current sign.
"""
import argparse
from array import array
from pathlib import Path
import sys
import expand
import literal
import write as W
from .access import Application, REFS
from .layout import Layout
from .match import Match, transfer
from .measure import Count, DEPTH, SIZES

SYNTAX = set('01v+*=<R|ESG')


class Locator:
    def __init__(self, targets):
        self.offsets = array('Q', [0])
        self.used = set()
        self.proofs = [0]
        self.pending = sorted(set(targets), reverse=True)
        self.hits = []

    def record(self, op, args, offset):
        if op in SYNTAX:
            self.offsets.append(offset)
            if op == 'v':
                self.used.add(int(args[0]))
        elif op == 'keep':
            self.proofs = [0] + [self.proofs[int(x)] for x in args]
        elif op == 'end':
            self.end = self.proofs[int(args[0])]

    def inference(self, op, args, start, n):
        while self.pending and self.pending[-1] <= start + n:
            i = self.pending.pop()
            k = REFS.get(op, 0)
            refs = [self.proofs[int(x)] for x in args[:k]]
            if op == 'pa':
                refs.append(int(args[0]))
                k += 1
            self.hits.append((i, start, n, op, refs, list(map(int, args[k:]))))
        self.proofs.append(start + n)


def arguments(path, offsets, args):
    rows, _ = expand.slice_dag(path, offsets, args)
    nodes = {}

    def at(j):
        return nodes[j] if j > 0 else -nodes[-j]

    for j in sorted(rows):
        op, xs = rows[j]
        nodes[j] = W.V(xs[0]) if op == 'v' else W.syntax(op, *map(at, xs))
    return list(map(at, args))


def show(open_node, node, depth):
    if depth < 0:
        return '…'
    neg, op, *xs = open_node(node)
    if op == 'v':
        return 'v'+str(xs[0])
    if not xs:
        return op
    return ('-' if neg else '') + '('+op + ' '+' '.join(show(open_node, x, depth - 1) for x in xs) + ')'


def display(opts, i, row, open_node):
    op, *args = row
    n = REFS.get(op, 0) + int(op == 'pa')
    operands = args[n:]
    print(i, op, *args[:n], *(f'#{j + 1}' for j in range(len(operands))))
    for j, x in enumerate(operands, 1):
        if opts.operand is not None and j != opts.operand:
            continue
        for bit in opts.path:
            neg, tag, *children = open_node(x)
            if tag == 'v' or len(children) != 2:
                raise ValueError('path continues beyond a leaf')
            x = children[int(bit)]
        print(f'  #{j}', show(open_node, x, opts.show_depth))
    if opts.operand is not None and not 1 <= opts.operand <= len(operands):
        raise IndexError('missing formula or term operand')


def resolve(opts, layout, i, start, length, op, refs, xs):
    def plain(x):
        return x < 0, *layout.open(abs(x))

    if op in SIZES:
        app = Application(layout, SIZES[op], xs)
        if length != app.total:
            raise ValueError('application size')
        open_node = app.constructor
        row = app.line(i - start)
    elif op in ('eq', 'id'):
        aux = layout.names.aux
        if op == 'id':
            proof = Match((xs[0], xs[0]), aux)
        else:
            proof = transfer(aux, *xs)
        proof.open = layout.open
        open_node = plain
        row = proof.seek(i - start, length, layout.size, layout.descend)
    else:
        display(opts, i, (op, *refs, *xs), plain)
        return
    k = REFS.get(row[0], 0)
    display(opts, i, (row[0], *(j + start for j in row[1:k + 1]), *row[k + 1:]), open_node)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('program', type=Path)
    parser.add_argument('source', type=Path)
    parser.add_argument('--at', type=int, action='append', default=[])
    parser.add_argument('--use', nargs=2, metavar=('KIND', 'NUMBER'))
    parser.add_argument('--share', action='store_true', help='reuse matched proofs within a selected call')
    parser.add_argument('--operand', type=int)
    parser.add_argument('--path', default='')
    parser.add_argument('--show-depth', type=int, default=2)
    opts = parser.parse_args()
    if not 0 <= opts.show_depth <= 10 or set(opts.path) - set('01'):
        parser.error('use depth 0 through 10 and a binary path')
    if opts.path and opts.operand is None:
        parser.error('--path requires --operand')
    sys.setrecursionlimit(100000)
    W.run('/dev/null')
    literal.install()
    count = Count(opts.program, DEPTH)
    if opts.use:
        op, number = opts.use
        offsets, uses, used = expand.index_source(opts.source)
        use = next((u for u in uses if u[:2] == (op, int(number))), None)
        if use is None:
            parser.error('no such proof application')
        layout = Layout(expand.Extractor(used, DEPTH, opts.program), count)
        xs = arguments(opts.source, offsets, use[-1])
        app = Application(layout, SIZES[op], xs)
        if opts.share:
            app.share()
        print(op, number, 'core ends at', app.head, 'application ends at', app.total)
        for i in opts.at:
            if i < 0:
                i += 1 + app.total
            display(opts, i, app.line(i), app.constructor)
    else:
        if opts.share:
            parser.error('--share requires --use')
        if not opts.at or min(opts.at) < 1:
            parser.error('supply a positive global address with --at')
        lookup = Locator(opts.at)
        count.scan(opts.source, lookup)
        if lookup.pending:
            parser.error('outside the proof')
        print('end', lookup.end)
        layout = Layout(expand.Extractor(lookup.used, DEPTH, opts.program), count)
        for i, start, n, op, refs, args in lookup.hits:
            xs = arguments(opts.source, lookup.offsets, args)
            resolve(opts, layout, i, start, n, op, refs, xs)
    W.out.close()


if __name__ == '__main__':
    main()

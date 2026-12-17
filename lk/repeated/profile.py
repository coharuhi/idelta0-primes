"""Profile induction matrices and count cuts in a checked LK body and its expansion.

Run from lk/ with python3 -m repeated.profile certs/program/steps.txt
certs/wphp.lk certs/unbounded.lk. Use the same command in the shorter build.
This reads verified data. It does not check the proofs. See proof-extraction.pdf.
"""
import argparse
from collections import Counter
from functools import cache
import os
import subprocess
import sys
from tempfile import TemporaryDirectory
from pathlib import Path

import write as W
from wide_depth import WIDE_DEPTH
from . import graph
from .seek import Derivation

# (quantifier depth, sufficient Sigma level, sufficient Pi level).
ATOM = (0, 0, 0)


@cache
def neg(x):
    q, s, p = x
    return q, p, s


@cache
def join(x, y):
    return tuple(map(max, x, y))


@cache
def exists(x):
    q, s, _ = x
    k = max(1, s)
    return q + 1, k, k + 1


def sign(ref, value):
    return value if ref > 0 else neg(value)


def grow(x, n):
    """The unclipped graph after n growth steps. See check_layer below."""
    if n == 0:
        return x
    q, s, _ = x
    q = max(q + 6, SIDE[0]) + (n - 1) * 6
    s = max(s + 3, SIDE[1]) + (n - 1) * 3
    return q, s, s + 1


def check_layer():
    """Compute fixed side branches and verify the sole path to the child."""
    W.run(os.devnull)
    local = list(map(W.V, range(9)))
    bank = list(map(W.V, range(9, 15)))
    atom = W.R(W.O, W.Z)
    root = graph.layer(local, bank, *([W.O] * 7), atom)
    W.out.close()
    paths = []

    def walk(i, path=''):
        op, *a = W.expr[abs(i)]
        if i < 0:
            return neg(walk(-i, path + '-'))
        if op == 'R':
            paths.append(path)
        if op == '|':
            return join(*(walk(v, path) for v in a))
        if op == 'E':
            return exists(walk(a[-1], path + 'E'))
        return ATOM

    side = walk(root)
    def nnf(path):
        minus = False
        prefix = ''
        for ch in path:
            if ch == '-':
                minus = not minus
            else:
                prefix += 'A' if minus else 'E'
        return prefix + ('-' if minus else '+')

    if list(map(nnf, paths)) != ['EAEEAA-'] or side[2] != side[1] + 1:
        raise ValueError('growth formula changed')
    return side


SIDE = (9, 6, 7)


class Blocks:
    def __init__(self, path):
        self.code = Derivation(path, 1).blocks
        self.counts = {k: Counter(op for op, _ in b.code[1:]) for k, b in self.code.items()}
        if self.counts['pair']['ind'] or self.code['seed'].size != (0, 0):
            raise ValueError('check the composition and seed blocks')

    def count(self, op, n):
        k = self.counts
        return (k['common'][op] + k['end'][op] + (n - 1) * k['pair'][op]
                + (n // 2) * (k['even'][op] + k['odd'][op]))

    @cache
    def internal(self, weight, n):
        """Max over all ind lines of the repeated program for one weight."""
        @cache
        def value(block, prev, i):
            if i < 0:
                return neg(value(block, prev, -i))
            if i <= 100000:
                block = 'common'
            op, a = self.code[block].code[i if block == 'common' else i - 100000]
            if op == 'take':
                # The verified formula ports supply the *signed* previous
                # graph with different term arguments. These preserve shape.
                if block in ('even', 'odd') and a[0] == 1:
                    return prev
                if block == 'end' and a[0] in (1, 2):
                    return weight if a[0] == 1 else prev
                raise ValueError((block, op, a))
            if op == 'R':
                return weight
            if op in ('=', '<'):
                return ATOM
            if op == 'E':
                return exists(value(block, prev, a[-1]))
            if op == '|':
                return join(*(value(block, prev, v) for v in a))
            raise ValueError((block, op, a))

        # grow and every formula operation are monotone in all components.
        # The last occurrence of each parity suffices, even at depth 1.
        high = ATOM
        for tag, k in [('common', 0), ('even', n - 2), ('odd', n - 1), ('end', n)]:
            for op, args in self.code[tag].code[1:]:
                if op == 'ind':
                    high = join(high, value(tag, grow(weight, k), args[-1]))
        value.cache_clear()
        return high


# The last two pairs are paper estimates with alternative graph definitions.
# Only their block counts have meaning, so the depth component is omitted.
ZERO = (ATOM, ATOM, (0, 0), (0, 0))


@cache
def complement(x):
    a, b, c, d = x
    return neg(a), neg(b), c[::-1], d[::-1]


@cache
def either(x, y):
    return tuple(map(join, x, y))


@cache
def quantify(x):
    a, b, c, d = x
    return exists(a), exists(b), exists((0, *c))[1:], exists((0, *d))[1:]


@cache
def summed(x, n):
    _, b, c, d = x
    u, v = max(8, c[0]), max(8, d[0]) + n
    return ATOM, exists(grow(b, n)), (u, u + 1), (v, v + 1)


def scan(path, blocks, wide, predicate=ATOM):
    widths = {'S': 1 << 17, 'G': 1 << wide}
    table = [None]
    calls = Counter()
    keys = set()
    body = graphs = ZERO
    internal = ATOM
    cuts = inductions = lines = 0

    def get(ref):
        i = int(ref)
        return table[i] if i > 0 else complement(table[-i])

    with path.open('rb') as f:
        for line in f:
            op = line.split(None, 1)[0]
            if op in (b'0', b'1', b'v', b'+', b'*', b'=', b'<', b'R'):
                table.append(ZERO)
                if op == b'R' and predicate != ATOM:
                    table[-1] = (ATOM, predicate, (0, 0), (0, 0))
            elif op == b'|':
                _, x, y = line.split()
                table.append(either(get(x), get(y)))
            elif op == b'E':
                table.append(quantify(get(line.split()[-1])))
            elif op in (b'S', b'G'):
                table.append(summed(get(line.split()[-1]), widths[op.decode()]))
            elif op not in (b'end', b'keep'):
                lines += 1
                if op == b'ind':
                    inductions += 1
                    body = either(body, get(line.split()[-1]))
                elif op == b'cut':
                    cuts += 1
                elif op in (b'sum', b'wide'):
                    kind = 'S' if op == b'sum' else 'G'
                    args = line.split()[-3:]
                    keys.add((kind, *map(int, args)))
                    calls[kind] += 1
                    weight = get(args[-1])
                    n = widths[kind]
                    graphs = either(graphs, summed(weight, n))
                    internal = join(internal, blocks.internal(weight[1], n))

    print(path.name, 'wide depth', wide, 'syntax', len(table)-1, 'inferences', lines)
    print('body inductions', inductions, 'cuts', cuts)
    print('body matrices (atomic, literal, positive, universal)', body)
    print('graphs at calls (atomic, literal, positive, universal)', graphs)
    print('internal matrices', internal, 'overall literal', join(body[1], internal))
    for label, uses in [('numbered', calls), ('shared', Counter(k[0] for k in keys))]:
        def inserted(op):
            return sum(m * blocks.count(op, widths[k]) for k, m in uses.items())
        print(label, dict(uses), 'inductions', inductions + inserted('ind'),
              'cuts', cuts + calls.total() + inserted('cut'))
    return body[1], cuts, inductions


def compare(program, blocks):
    """Compare the shortcut with scans of complete small primitive streams."""
    with TemporaryDirectory() as tmp:
        for depth in (1, 2, 3):
            path = Path(tmp) / f'depth{depth}.lk'
            subprocess.run([sys.executable, '-B', '-m', 'repeated.seek', program,
                            str(depth), '--write', path], check=True)
            n = 1 << depth
            for predicate in (ATOM, (21, 12, 13), (21, 13, 12)):
                actual = scan(path, blocks, WIDE_DEPTH, predicate)
                predicted = (blocks.internal(predicate, n), blocks.count('cut', n),
                             blocks.count('ind', n))
                if actual != predicted:
                    raise ValueError((actual, predicted))
    print('OK  program profiles agree with direct scans at depths 1, 2 and 3')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('program', type=Path)
    parser.add_argument('bodies', type=Path, nargs='+')
    parser.add_argument('--test', action='store_true', help='also scan small primitive streams')
    options = parser.parse_args()
    if check_layer() != SIDE:
        raise ValueError('unexpected side branches')
    program = Blocks(options.program)
    if options.test:
        compare(options.program, program)
    print('one layer on atom', SIDE)
    for k, c in program.counts.items():
        print(k, 'ind', c['ind'], 'cut', c['cut'])
    for file in options.bodies:
        scan(file, program, WIDE_DEPTH)

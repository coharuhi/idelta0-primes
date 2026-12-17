"""Compare the standalone arithmetic input with the original summation line.

Only the two files are read. No imports from the writer, the register
compiler, or the proof checker are needed for the comparison.
"""
from array import array
import argparse
from pathlib import Path


def need(condition):
    if not condition:
        raise ValueError('arithmetic instance mismatch')


def compare(source, weight, index):
    # The input file has a separate syntax namespace ending in an
    # expression for the weight and an ordered list of parameter names.
    data = [None]
    free = [0]
    with weight.open('rb') as inp:
        for row in inp:
            op, *args = row.split()
            if op == b'goal':
                root, = map(int, args)
                break
            xs = tuple(map(int, args))
            if op == b'v':
                n, = xs
                need(3500 <= n < 3750)
                mask = 1 << n
            elif op in (b'0', b'1'):
                need(not xs)
                mask = 0
            else:
                a, c = xs
                need(op in (b'+', b'*', b'=', b'<', b'|', b'E'))
                need(0 < abs(a) < len(data) and 0 < abs(c) < len(data))
                if op == b'E':
                    need(a > 0 and data[a][0] == b'v')
                    mask = free[abs(c)] & ~free[a]
                else:
                    mask = free[abs(a)] | free[abs(c)]
            data.append((op, *xs))
            free.append(mask)
        mode, *fields = next(inp).split()
        need(mode in (b'instance', b'parameters') and next(inp, None) is None)
        i, r, *outer = map(int, fields)
    need(0 < abs(root) < len(data) and i != r)
    fixed = mode == b'instance'
    if fixed:
        tag, left, right = data[abs(root)]
        need(root < 0 and tag == b'|' and right < 0 and -right < len(data))
        tag, length, cap = data[-right]
        need(tag == b'=')
        root = -left

    need(all(3500 <= v < 3750 for v in (i, r, *outer)))
    need(0 < abs(root) < len(data))
    mask = free[abs(root)] & ~((1 << i) | (1 << r))
    if fixed:
        need(0 < length < len(data) and 0 < cap < len(data))
        mask |= free[length] | free[cap]
    need(len(set(outer)) == len(outer) and sum(1 << v for v in outer) == mask)

    with source.open('rb') as inp:
        location = array('Q', [0])
        position = 0
        for line in inp:
            op = line.split(None, 1)[0]
            if op in (b'0', b'1', b'v', b'+', b'*', b'<', b'=', b'|', b'E', b'R', b'S', b'G'):
                location.append(position)
            elif op == b'sum':
                index -= 1
                if not index:
                    break
            position += len(line)
        need(index == 0)
        h, B, U, b, N, K, x, y, f = map(int, line.split()[1:])

        def node(ref):
            need(0 < abs(ref) < len(location))
            inp.seek(location[abs(ref)])
            tag, *xs = inp.readline().split()
            return tag, *map(int, xs)

        names = {}

        def rename(old, new):
            need(names.setdefault(old, new) == new)

        def assign(ref, new):
            op, old = node(ref)
            need(ref > 0 and op == b'v')
            rename(old, new)

        checks = [(f, root)]
        if fixed:
            for ref, target in zip((h, B, U, b), (480,500,481,482)):
                assign(ref, target)
            checks.extend([(N, length), (K, cap)])
        assign(x, i)
        assign(y, r)
        seen = set()
        while checks:
            a, c = checks.pop()
            need(0 < abs(c) < len(data) and (a < 0) == (c < 0))
            if (a, c) in seen:
                continue
            seen.add((a, c))
            op, *xs = node(a)
            actual, *ys = data[abs(c)]
            need(op == actual and op in (b'v', b'0', b'1', b'+', b'*', b'=', b'<', b'E', b'|'))
            if op == b'v':
                rename(*xs, *ys)
                need(3500 <= ys[0] < 3750)
            else:
                checks.extend(zip(xs, ys, strict=True))
        need(len(set(names.values())) == len(names))
        need(set(outer) <= set(names.values()))
    print('OK  matched arithmetic weight and argument names at byte', position)
    if fixed:
        print('OK  matched all six numerical arguments up to injective variable renaming')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('source', type=Path)
    parser.add_argument('weight', type=Path)
    parser.add_argument('--index', type=int, default=1)
    opts = parser.parse_args()
    compare(opts.source, opts.weight, opts.index)

"""Experimental literal LK extraction. Full-size output is prohibitively large.

A sample uses a real weight from a proof but smaller growth exponents. Only
the full mode uses the original depths and retains the original final goal.
"""
import argparse
from functools import cache
from pathlib import Path
import sys
from repeated import instantiate, graph
from repeated.match import Match, transfer
from repeated.measure import DEPTH, SIZES
import literal
import write as W
from proof.library.wide_schema import rule

SYNTAX = set('01v+*=<R|ESG')
ARITY = {'refl': 0, 'ind': 0, 'w': 1, 'c': 1, 'or': 1, 'ex': 1, 'all': 1, 'and': 2, 'cut': 2}
RESERVED = {240, 241, 242, 280, 281, 282, *range(3906, 3913)}


def weight(i, r, f):
    return lambda x, y: W.sub(W.sub(f, i, x), r, y)


class Extractor:
    def __init__(self, used, depths, program, numbered=False):
        self.numbered = numbered
        self.program = program
        self.depths = depths
        # The source, intermediate template proofs, graph definitions and
        # fresh eigenvariables for alpha conversion have disjoint alphabets.
        spare = iter(sorted(set(range(4096)) - used - RESERVED))
        self.aux = [W.V(next(spare)) for _ in range(32)]
        self.local = [W.V(next(spare)) for _ in range(17)]
        self.slots = {}
        variables = {a[0] for block in instantiate.read(program).values()
                     for op, a in block.code[1:] if op == 'v'}
        self.names = {x: next(spare) for x in sorted(variables)}
        self.spare = list(spare)
        self.bridges = {}

    def banks(self, level):
        A, V, C, D = self.registers(level)
        return ((*self.local[9:13], A, V), (*self.local[13:], C, D))

    def binders(self, level):
        # The program and its application use literally the same graph
        # binders. Only the outer logical shell needs binder matching.
        binder = dict(zip([240, 241, 242, 280, 281, 45, 283, 44, 3820], self.local))
        for j, bank in enumerate(self.banks(level)):
            binder.update(zip([3100 + 6 * j + k for k in (0, 1, 2, 3, 5, 4)], bank))

        def names(v):
            return W.expr[binder[v]][1] if v in binder else self.rename(v)

        return names

    def rename(self, old):
        return self.names[old]

    def registers(self, level):
        # Only the start and the value are substituted into a weight. The
        # names used for these two arguments must be fresh for nested sums.
        if level not in self.slots:
            if level < 1 or 4 * level > len(self.spare):
                raise ValueError('not enough fresh graph variables')
            self.slots[level] = list(map(W.V, self.spare[4 * level - 4:4 * level]))
        return self.slots[level]

    @cache
    def graph(self, op, level, h, B, U, b, N, t, v, i, r, f):
        """Expand the bounded graph bottom up. No proof step is used here."""
        banks = self.banks(level)
        e = self.local[8]
        start, value = banks[0][-2:]
        inner = graph.seed(start, value, e, weight(i, r, f)(start, value))
        depth = self.depths[op]
        powers = graph.powers(h, depth)

        def lengths(d, L):
            if d == 0:
                yield L
            else:
                yield from lengths(d - 1, L)
                yield from lengths(d - 1, W.mul(powers[d - 1], L))

        for n, L in enumerate(lengths(depth, W.O)):
            s, val = (W.Z, v) if n + 1 == 1 << depth else banks[1 - n % 2][-2:]
            inner = graph.layer(self.local[:9], banks[n % 2], h, B, U, b, L, s, val, inner)
        return graph.clip(e, N, t, v, inner)

    def bridge(self, source, target):
        """Produce -source, target by paired identity expansion, including alpha."""
        done = self.bridges
        stack = [(source, target)]
        while stack:
            key = left, right = stack[-1]
            if key in done:
                stack.pop()
                continue
            if left == right:
                done[key] = W.identity(left)
                continue
            if left < 0 and right < 0:
                dual = -right, -left
                if dual in done:
                    done[key] = done[dual]
                else:
                    stack.append(dual)
                continue
            if left < 0 or right < 0:
                raise ValueError('polarity mismatch')
            op, a, b = W.expr[left]
            other, c, d = W.expr[right]
            if op != other or op not in ('|', 'E'):
                raise ValueError(('different formulas', W.show(left), W.show(right)))
            if op == '|':
                if (a, c) not in done or (b, d) not in done:
                    stack.extend([(a, c), (b, d)])
                    continue
                i = W.line('or', W.line('w', done[a, c], d), c, d)
                j = W.line('or', W.line('w', done[b, d], c), c, d)
                done[key] = W.line('and', i, j, -a, -b)
            else:
                mask = W.masks[left] | W.masks[right]
                z = next(x for x in self.aux if not W.masks[x] & mask)
                sub = W.sub(b, a, z), W.sub(d, c, z)
                if sub not in done:
                    stack.append(sub)
                    continue
                p = W.line('ex', done[sub], c, d, z)
                done[key] = W.line('all', p, a, -b, z)
        return done[source, target]

    def theorem(self, op, level, args):
        h, B, U, b, N, K, i, r, f = args

        def make(tag, *xs):
            if tag == 'G':
                return self.graph(op, level, *xs)
            return W.syntax(tag, *xs)

        expected = rule(make, W.sub, *args, self.depths[op])
        general = instantiate.prove(self.program, self.depths[op], weight(i, r, f),
                                    self.binders(level), self.aux if self.numbered else None)
        raw = general.f
        binders = []
        for term in args[:6]:
            tag, x, body = W.expr[-raw]
            if tag != 'E' or raw > 0:
                raise ValueError('missing universal prefix')
            binders.append((x, body, term))
            raw = W.sub(-body, x, term)
        n = (Match((raw, expected), self.aux).emit() if self.numbered
             else self.bridge(raw, expected))
        for args in reversed(binders):
            n = W.line('ex', n, *args)
        return W.fact(expected, W.line('cut', general.n, n, general.f))

    def declaration(self, op, args, level):
        if op in DEPTH:
            return self.graph(op, level, *args)
        return W.syntax(op, *args)

    def convert(self, src):
        """Preserve the body proof DAG and replace every affected leaf."""
        nodes, levels, proofs = [0], [0], [0]

        def term(i):
            return nodes[abs(i)] if i > 0 else -nodes[-i]

        for row in src:
            op, *fields = row.split()
            xs = list(map(int, fields))
            if op in SYNTAX:
                args = xs if op == 'v' else list(map(term, xs))
                level = 0 if op == 'v' else max((levels[abs(x)] for x in xs), default=0)
                level += int(op in DEPTH)
                levels.append(level)
                nodes.append(self.declaration(op, args, level))
                continue
            if op == 'keep':
                proofs = [0] + [proofs[j] for j in xs]
                continue
            if op == 'end':
                if next(src, None) is not None:
                    raise ValueError('trailing proof data')
                return proofs[xs[0]]
            if op in SIZES:
                n = self.theorem(SIZES[op], 1 + levels[abs(xs[-1])], list(map(term, xs))).n
            elif op == 'id':
                f = term(xs[0])
                n = Match((f, f), self.aux).emit() if self.numbered else W.identity(f)
            elif op == 'eq':
                args = list(map(term, xs))
                n = (transfer(self.aux, *args).emit() if self.numbered
                     else instantiate.transport(*args))
            elif op == 'pa':
                n = W.line(op, xs[0], *map(term, xs[1:]))
            else:
                k = ARITY[op]
                n = W.line(op, *(proofs[j] for j in xs[:k]), *map(term, xs[k:]))
            proofs.append(n)
        raise ValueError('missing end')


def sample(path, instruction, index, depth, program, numbered=False):
    """Slice the syntax DAG backwards from one actual proof line."""
    offsets, uses, used = index_source(path, (instruction, index))
    if not uses or uses[-1][:2] != (instruction, index):
        raise ValueError('no such instance')
    instance(path, offsets, uses[-1], depth, used, program, numbered)


def index_source(path, stop=None):
    """Keep offsets instead of loading millions of unused declarations."""
    from array import array
    offsets = array('Q', [0])
    count = dict.fromkeys(SIZES, 0)
    offset = 0
    uses, used = [], set()
    with path.open('rb') as src:
        for line in src:
            if line[:2] == b'v ':
                used.add(int(line[2:]))
            if len(line) == 2 or line[1] == 32:
                if line[:1] not in (b'w', b'c'):
                    offsets.append(offset)
            elif line.startswith((b'sum ', b'wide ')):
                key, rest = line.split(b' ', 1)
                op = key.decode('ascii')
                count[op] += 1
                uses.append((op, count[op], offset, list(map(int, rest.split()))))
                if stop == (op, count[op]):
                    break
            offset += len(line)
    return offsets, uses, used


def slice_dag(path, offsets, args):
    with path.open('rb') as src:
        pending = list(map(abs, args))
        used, rows = set(), {}
        while pending:
            j = pending.pop()
            if j in rows:
                continue
            src.seek(offsets[j])
            op, *fields = src.readline().decode('ascii').split()
            xs = list(map(int, fields))
            rows[j] = op, xs
            if op == 'v':
                used.add(xs[0])
            else:
                pending.extend(map(abs, xs))
    return rows, used


def instance(path, offsets, use, depth, occupied, program, numbered=False):
    instruction, index, offset, args = use
    print(f'{path.name} {instruction} {index} at byte {offset}', flush=True)
    rows, used = slice_dag(path, offsets, args)
    out = Extractor(occupied, dict.fromkeys(DEPTH, depth), program, numbered)
    nodes, levels = {}, {}

    def ref(x):
        return nodes[x] if x > 0 else -nodes[-x]

    for j in sorted(rows):
        op, xs = rows[j]
        level = 0 if op == 'v' else max((levels[abs(x)] for x in xs), default=0)
        levels[j] = level + int(op in DEPTH)
        nodes[j] = out.declaration(op, xs if op == 'v' else list(map(ref, xs)), levels[j])
    level = levels[abs(args[-1])] + 1
    print(f'{len(rows)} input declarations, nesting {level}, test depth {depth}', flush=True)
    p = out.theorem(SIZES[instruction], level, list(map(ref, args)))
    free = W.masks[abs(p.f)]
    W.finish(W.gens([W.V(i) for i in sorted(used) if (free >> i) & 1], p))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('program', type=Path)
    parser.add_argument('source', type=Path)
    parser.add_argument('output', type=Path)
    select = parser.add_mutually_exclusive_group(required=True)
    select.add_argument('--sample', choices=SIZES)
    select.add_argument('--full', action='store_true',
                        help='retain the original depths (astronomical resource requirements)')
    parser.add_argument('--numbered', action='store_true', help='use the exact ordering of the inference index')
    parser.add_argument('--index', type=int, default=1)
    parser.add_argument('--test-depth', type=int)
    args = parser.parse_args()
    if args.full and (args.test_depth is not None or args.index != 1):
        parser.error('depth and index are only options for a sample')
    if args.sample and (args.index < 1 or args.test_depth not in range(43)):
        parser.error('use --test-depth 0 through 42 and a positive index')
    if args.output.suffix != '.lk' or args.output.exists() or args.output.with_suffix('.goal').exists():
        parser.error('choose a new .lk output path')
    sys.setrecursionlimit(100000)
    W.run(args.output)
    literal.install()
    if args.sample:
        sample(args.source, args.sample, args.index, args.test_depth, args.program, args.numbered)
    else:
        with args.source.open('rb') as src:
            used = {int(row[2:]) for row in src if row.startswith(b'v ')}
        out = Extractor(used, DEPTH, args.program, args.numbered)
        with args.source.open(encoding='ascii') as src:
            top = out.convert(src)
        print('end', top, file=W.out)
        W.out.close()
        print('Use the original independent goal for replay.')
    print(W.total_lines, 'primitive inferences')


if __name__ == '__main__':
    main()

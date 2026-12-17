"""Read a single instruction at any depth, without running earlier blocks.

The two address spaces are one-based as in check.py. All references are
absolute here, including when a streaming renderer could have used keep.
"""
import argparse
from dataclasses import dataclass
from functools import cache
from pathlib import Path

SYNTAX = set('01v+*=<R|E')
META = {'arg', 'input', 'take'}


@dataclass
class Call:
    name: str
    start: tuple  # syntax and inference counts just before the block
    scalars: tuple = ()
    banks: tuple = ()
    premises: tuple = ()


class Block:
    def __init__(self, src, count, ports=None):
        self.code = [None]
        self.indices = [[], []]
        self.register = [None]
        self.inductions = 0
        for i in range(1, count + 1):
            tag, *args = next(src).split()
            self.code.append((tag, tuple(map(int, args))))
            if tag in META:
                self.register.append(None)
            else:
                kind = int(tag not in SYNTAX)
                self.indices[kind].append(i)
                self.register.append((kind, len(self.indices[kind])))
                self.inductions += int(tag == 'ind')
        self.size = tuple(map(len, self.indices))
        self.outputs = () if ports is None else tuple(map(int, next(src).split()))
        if ports is not None and len(self.outputs) != ports + 2:
            raise ValueError('bad output register count')


def plus(a, b):
    return a[0] + b[0], a[1] + b[1]


class Derivation:
    def __init__(self, path, depth):
        if not 0 <= depth <= 42:
            raise ValueError('depth must be between 0 and 42')
        self.depth = depth
        self.blocks = {}
        with path.open() as src:
            n, m = map(int, next(src).split())
            self.blocks['common'] = common = Block(src, m)
            for _ in range(5):
                tag, count = next(src).split()
                self.blocks[tag] = Block(src, int(count), n)
            if next(src, None) is not None:
                raise ValueError('trailing program data')
        self.common = Call('common', (0, 0))

        def find(tag, *args):
            r = common.code.index((tag, args))
            return common.register[r][1]

        self.start = plus(common.size, (depth, 0))
        self.powers = [find('v', 480)] + [common.size[0] + i for i in range(1, depth + 1)]
        self.initial = (find('1'), find('v', 534))
        if self.blocks['seed'].size != (0, 0):
            raise ValueError('seed must be in common prefix')
        if self.blocks['odd'].size != self.blocks['even'].size:
            raise ValueError('different leaf sizes')
        self.tail = plus(self.start, self.size(depth))
        self.total = plus(self.tail, self.blocks['end'].size)
        self.last = Call('end', self.tail, (None, None, self.powers[-1]), (0, 1 << depth),
                       (self.top(self.bank(0)), self.top(self.node(depth, 0))))
        self.root = self.top(self.last)
        self.inductions = (common.inductions + self.blocks['end'].inductions +
                         ((1 << depth) - 1) * self.blocks['pair'].inductions +
                         (((1 << depth) + 1) // 2) * self.blocks['even'].inductions +
                         ((1 << depth) // 2) * self.blocks['odd'].inductions)

    @cache
    def size(self, d):
        leaves = 1 << d
        join = plus((2, 0), self.blocks['pair'].size)
        return tuple(leaves * a + (leaves - 1) * b for a, b in zip(self.blocks['even'].size, join))

    def resolve(self, call, i):
        if i < 0:
            return -self.resolve(call, -i)
        if i == 0:
            raise ValueError('unused register')
        if i <= 100000:
            return self.blocks['common'].register[i][1]
        block = self.blocks[call.name]
        pos = i - 100000
        tag, args = block.code[pos]
        if tag == 'arg':
            return call.scalars[args[0]]
        if tag == 'input':
            return call.premises[args[0] - 1]
        if tag == 'take':
            previous = self.bank(call.banks[args[0] - 1])
            ref = self.blocks[previous.name].outputs[args[1] + 2]
            return self.resolve(previous, ref)
        kind, num = block.register[pos]
        return call.start[kind] + num

    def top(self, call):
        return self.resolve(call, self.blocks[call.name].outputs[0])

    def bank(self, i):
        return self.node(0, i - 1) if i else Call('seed', self.start)

    def layout(self, d, index):
        # Descend by the bits of the leftmost leaf of this subtree.
        start, terms = self.start, self.initial
        for height in range(self.depth - 1, d - 1, -1):
            if (index >> height) & 1:
                a, b = plus(start, self.size(height))
                terms = a + 1, a + 2
                start = a + 2, b
        return start, terms

    def node(self, d, index):
        start, terms = self.layout(d, index)
        if d == 0:
            return Call('odd' if index % 2 else 'even', start, terms, (index,))
        half = 1 << (d - 1)
        size = self.size(d - 1)
        here = plus(plus(plus(start, size), (2, 0)), size)

        def last(i):
            # The last proof in a pair register is always local.
            if d == 1:
                return self.top(self.node(0, i))
            begin, _ = self.layout(d - 1, i)
            count = plus(begin, self.size(d - 1))
            p = self.blocks['pair']
            pos = p.outputs[0] - 100000
            kind, offset = p.register[pos]
            if kind != 1:
                raise ValueError('expected sequent')
            return count[1] - p.size[1] + offset

        return Call('pair', here, (*terms, self.powers[d - 1]),
                    (index, index + half, index + 2 * half), (last(index), last(index + half)))

    def line(self, kind, i):
        if not 1 <= i <= self.total[kind]:
            raise IndexError('address out of range')

        def emit(call):
            block = self.blocks[call.name]
            j = block.indices[kind][i - call.start[kind] - 1]
            op, args = block.code[j]
            n = int(op in ('v', 'pa'))
            return op, *args[:n], *(self.resolve(call, x) for x in args[n:])

        if i <= self.blocks['common'].size[kind]:
            return emit(self.common)
        if i <= self.start[kind]:
            x = self.powers[i - self.blocks['common'].size[0] - 1]
            return '*', x, x
        if i > self.tail[kind]:
            return emit(self.last)
        index = 0
        for d in range(self.depth, 0, -1):
            start, args = self.layout(d, index)
            finish = plus(start, self.size(d - 1))
            if i <= finish[kind]:
                continue
            if kind == 0 and i <= finish[0] + 2:
                return '*', self.powers[d - 1], args[i - finish[0] - 1]
            next_start = plus(finish, (2, 0))
            if i <= plus(next_start, self.size(d - 1))[kind]:
                index += 1 << (d - 1)
                continue
            return emit(self.node(d, index))
        return emit(self.node(0, index))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('program', type=Path)
    parser.add_argument('depth', type=int)
    parser.add_argument('--proof', type=int, action='append', default=[])
    parser.add_argument('--syntax', type=int, action='append', default=[])
    parser.add_argument('--write', type=Path, help='write every line, with absolute references')
    args = parser.parse_args()
    p = Derivation(args.program, args.depth)
    print(p.total[0], 'syntax declarations,', p.total[1], 'primitive inferences,',
          p.inductions, 'bounded inductions')
    for kind, addresses in enumerate([args.syntax, args.proof]):
        for i in addresses:
            print('proof' if kind else 'syntax', i, *p.line(kind, i))
    print('end', p.root)
    if args.write:
        with args.write.open('x', encoding='ascii') as out:
            for kind, n in enumerate(p.total):
                for i in range(1, n + 1):
                    print(*p.line(kind, i), file=out)
            print('end', p.root, file=out)

if __name__ == '__main__':
    main()

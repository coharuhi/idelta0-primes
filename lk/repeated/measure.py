"""Exact inference counts for a particular primitive expansion, with cuts.

An identity or a transport descends both argument formulas in parallel.
There is one inference at a literal, two more at a quantifier and five
more at a binary connective. The same count applies to binder renaming.
No sharing inside these auxiliary derivations is assumed.
"""
from functools import cache
from pathlib import Path
import argparse
import write as W
from proof.library.wide_schema import rule
from wide_depth import WIDE_DEPTH
from . import graph
from .seek import Derivation

DEPTH = {'S': 17, 'G': WIDE_DEPTH}
SIZES = {'sum': 'S', 'wide': 'G'}


def shape(op, xs):
    if op in ('=', '<', 'R'):
        return 1
    if op == '|':
        return 5 + abs(xs[0]) + abs(xs[1])
    if op == 'E':
        return 2 + abs(xs[1])
    if op in ('v', '0', '1', '+', '*'):
        return 0
    raise ValueError(op)


def costs():
    """Obtain the two additive constants from the literal formulas."""

    @cache
    def size(i):
        op, *xs = W.expr[i]
        return shape(op, [size(abs(x)) for x in xs] if op in ('|', 'E') else ())

    local = list(map(W.V, range(9)))
    bank = list(map(W.V, range(9, 15)))
    atom = W.EQ(W.O, W.Z)
    inside = graph.seed(W.O, W.O, W.O, atom)
    outer = graph.clip(local[-1], W.O, W.O, W.O, inside)
    layer = graph.layer(local, bank, *([W.O] * 7), atom)
    return size(abs(outer)) - 1, size(abs(layer)) - 1


def application(weight, extra):
    """Cost of the single matched-formula derivation before six ex and cut."""

    def mk(op, *xs):
        if op == 'G':
            return extra + weight
        return shape(op, xs)

    return abs(rule(mk, lambda f, x, t: f, *([0] * 8), weight, 0))


class Count:
    def __init__(self, path, depths):
        self.depths = depths
        self.program = {k: Derivation(path, d) for k, d in depths.items()}
        base, layer = costs()
        self.base, self.layer = base, layer
        self.extra = {k: base + (layer << d) for k, d in depths.items()}
        common = self.program['S'].blocks['common']
        # A predicate substitution changes only these primitive leaves.
        atoms = {i for i, row in enumerate(common.code) if row and row[0] == 'R'}
        self.leaves = []
        for j in common.indices[1]:
            op, args = common.code[j]
            if op in ('id', 'eq') and abs(args[-1]) in atoms:
                self.leaves.append(common.register[j][1])
        for name, block in self.program['S'].blocks.items():
            if name == 'common':
                continue
            for op, args in block.code[1:]:
                if op == 'R' or (op in ('id', 'eq') and abs(args[-1]) in atoms):
                    raise ValueError('predicate leaf outside the common prefix')

    def specialize(self, tag, weight):
        return self.program[tag].total[1] + len(self.leaves) * (weight - 1)

    def call(self, tag, weight):
        return self.specialize(tag, weight) + application(weight, self.extra[tag]) + 7

    def scan(self, path, locate=None):
        # The syntax table is permanent. A keep changes only references,
        # and a cut on an earlier lemma never recopies its derivation.
        table = [0]
        total = count = ind = extra_ind = changed = added = 0
        uses = dict.fromkeys(DEPTH, 0)
        weights = {k: set() for k in DEPTH}
        costs_by_tag = dict.fromkeys(DEPTH, 0)
        offset = 0
        with path.open(encoding='ascii', newline='') as src:
            for line in src:
                op, *args = line.split()
                if locate is not None:
                    locate.record(op, args, offset)
                    offset += len(line)
                if op in ('0', '1', 'v', '+', '*'):
                    table.append(0)
                elif op in ('=', '<', 'R'):
                    table.append(1)
                elif op in ('E', '|'):
                    table.append(shape(op, [table[abs(int(j))] for j in args]))
                elif op in DEPTH:
                    table.append(self.extra[op] + table[abs(int(args[-1]))])
                elif op in ('keep', 'end'):
                    continue
                else:
                    n = 1
                    if op in SIZES:
                        tag = SIZES[op]
                        n = self.call(tag, table[abs(int(args[-1]))])
                        extra_ind += self.program[tag].inductions
                        weights[tag].add(tuple(map(int, args[-3:])))
                        uses[tag] += 1
                        costs_by_tag[tag] += n
                    elif op in ('id', 'eq'):
                        n = table[abs(int(args[-1]))]
                        changed += int(n != 1)
                        added += n - 1
                    elif op == 'ind':
                        ind += 1
                    if locate is not None:
                        locate.inference(op, args, total, n)
                    count += 1
                    total += n
        print(path.name, count, 'source inferences,', ind, 'source inductions')
        print(changed, 'compound identities/transports costing', added, 'additional inferences')
        for k in DEPTH:
            print(uses[k], k, 'calls costing', costs_by_tag[k], 'inferences')
        print(total, 'primitive inferences including', ind + extra_ind, 'bounded inductions')
        # Matched proofs contain no inductions. Reusing a general proof
        # removes exactly its own inductions from the second application.
        shared = ind + sum(len(weights[k]) * self.program[k].inductions for k in DEPTH)
        print('With --share:', len(weights['S']), 'short and', len(weights['G']),
              'wide general proofs,', shared, 'bounded inductions')
        return total, ind + extra_ind


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('program', type=Path)
    parser.add_argument('proof', type=Path, nargs='+')
    args = parser.parse_args()
    W.run('/dev/null')
    count = Count(args.program, DEPTH)
    print('Seed and clip', count.base, 'layer', count.layer, 'predicate leaves', len(count.leaves), flush=True)
    for path in args.proof:
        count.scan(path)
    W.out.close()


if __name__ == '__main__':
    main()

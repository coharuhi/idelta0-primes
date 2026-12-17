"""Generate the bounded summation derivations described in admissibility.md.

The writer uses schema_kernel to compute conclusions. The checker reads only
the emitted records and replays each operation starting from the five LK proofs.
"""
from functools import cache
import json
from pathlib import Path
import sys

from wide_depth import WIDE_DEPTH
import schema_kernel as K
from schema_kernel import V, call, fn, imp, make, mul, nodes, one, zero

records = []


def emit(op, *args):
    records.append((op, *args))
    return len(records)


@cache
def ref(node):
    """Serialize a term, formula or named graph once, with backward references."""
    if node < 0:
        return -ref(-node)
    op, *args = nodes[node]
    if op == 'v':
        return emit('v', *args)
    if op == 'fn':
        return emit('fn', args[0], *map(ref, args[1:]))
    return emit('make', op, *map(ref, args))


class Proof:
    def __init__(self, judgment, op, *args):
        self.judgment = judgment
        self.formula = judgment.conclusion
        self.number = emit(op, *args)

    def apply(self, *premises):
        result = K.apply(self.judgment, *(p.judgment for p in premises))
        return Proof(result, 'apply', self.number, *(p.number for p in premises))

    def specialize(self, terms, **graphs):
        result = K.specialize(self.judgment, terms, graphs)
        return Proof(result, 'specialize', self.number,
                     [(ref(x), ref(t)) for x, t in terms.items()],
                     [(name, ref(g)) for name, g in graphs.items()])

    def fold(self, name, target):
        return Proof(K.fold(self.judgment, name, target), 'fold', self.number, name, ref(target))

    def discharge(self, hypotheses):
        result = K.discharge(self.judgment, *hypotheses)
        return Proof(result, 'discharge', self.number, *map(ref, hypotheses))


def load(root, name, variables):
    proof = Proof(K.load(root / name), 'load', name)
    for x in variables:
        proof = Proof(K.open_forall(proof.judgment, x), 'open', proof.number, ref(x))
    return proof


def define(name, numbers, predicates, ports, body):
    K.define(name, numbers, predicates, ports, body)
    emit('define', name, list(map(ref, numbers)), predicates, list(map(ref, ports)), ref(body))


def antecedents(formula, count):
    hypotheses = []
    for _ in range(count):
        op, left, formula = nodes[formula]
        assert op == '|'
        hypotheses.append(-left)
    return hypotheses, formula


def graph_body(invariant, ports):
    """Read the relation from the totality clause of the interval invariant."""
    _, _, clauses = nodes[invariant]
    total = -nodes[-clauses][1]
    _, s, times = nodes[-total]
    _, t, exists = nodes[times]
    _, v, bounded = nodes[-exists]
    assert (s, t, v) == ports
    return -nodes[-bounded][2]


def clipped_graph(graph, length, t, v):
    u = V(3820)
    inside = make('<', u, make('+', length, one))
    clamp = K.conjunction(imp(inside, call(graph, zero, u, v)),
                          make('|', inside, make('=', v, zero)))
    body = K.conjunction(make('=', u, t), clamp)
    return make('E', u, K.conjunction(make('<', u, make('+', t, one)), body))


def fold_clip(formula, graph, length, answer):
    """Replace each clipped output by an application of the new binary graph."""
    @cache
    def visit(i):
        if i < 0:
            return -visit(-i)
        op, *args = nodes[i]
        if op == 'E':
            x, body = args
            if x == V(3820):
                # The first conjunct after the bound is u = t. The graph
                # application in the next conjunct supplies the value v.
                rest = -nodes[-body][2]
                eq, clamp = (-a for a in nodes[-rest][1:])
                t = nodes[eq][2]
                implication = -nodes[-clamp][1]
                v = nodes[nodes[implication][2]][-1]
                assert i == clipped_graph(graph, length, t, v)
                return call(answer, t, v)
            return make('E', x, visit(body))
        if op == '|':
            return make('|', *map(visit, args))
        return i

    return visit(formula)


def derive(root):
    h, B, U, b, cap, length, bound, n, power = map(V, (480, 500, 481, 482, 534, 535, 536, 537, 538))
    numbers = (h, B, U, b)
    params = (*numbers, cap)
    interval = (*params, length, bound)
    ports = tuple(map(V, (1550, 1551, 1560)))
    s, t, v = ports
    seed = load(root, 'seed', params)
    grow = load(root, 'grow', interval)
    compose = load(root, 'compose', (*interval, power))
    seal = load(root, 'seal', (*params, power))
    clip = load(root, 'clip', (*interval, n))

    gamma, base = antecedents(seed.formula, 9)
    assumptions = [Proof(K.assume(f), 'assume', ref(f)) for f in gamma]
    _, growth = antecedents(grow.formula, len(gamma))
    (invariant,), output = antecedents(growth, 1)

    def I(graph, span, limit):
        return K.replace(invariant, {length: span, bound: limit}, {'P1': graph})

    define('initial', numbers, [], ports, graph_body(base, ports))
    initial = fn('initial', *numbers)
    start = seed.apply(*assumptions).fold('initial', I(initial, one, cap))

    # T_0 is one growth step. T_(d+1) runs T_d twice, starting the
    # second run with the graph and the two bounds returned by the first.
    P = fn('P1')
    factor = h
    name = 'D0'
    define(name, (*numbers, length), ['P1'], ports, graph_body(output, ports))
    graph = fn(name, *numbers, length, P)
    target = imp(invariant, I(graph, mul(factor, length), mul(factor, bound)))
    rule = grow.apply(*assumptions).fold(name, target).discharge(gamma)

    for depth in range(1, WIDE_DEPTH + 1):
        span, limit = mul(factor, length), mul(factor, bound)
        second = rule.specialize({length: span, bound: limit}, P1=graph)
        twice = fn(name, *numbers, span, graph)
        combine = compose.specialize({power: factor}, P2=P, P3=graph, P4=twice)
        doubled = combine.apply(rule.apply(*assumptions), second.apply(*assumptions))
        name = f'D{depth}'
        define(name, (*numbers, length), ['P1'], ports, call(twice, *ports))
        factor = mul(factor, factor)
        graph = fn(name, *numbers, length, P)
        target = imp(invariant, I(graph, mul(factor, length), mul(factor, bound)))
        rule = doubled.fold(name, target).discharge(gamma)

        if depth not in (17, WIDE_DEPTH):
            continue
        run = rule.specialize({length: one, bound: cap}, P1=initial).apply(*assumptions)
        final = fn(name, *numbers, one, initial)
        result = seal.specialize({power: factor}, P2=initial, P4=final).apply(start, run)
        cut = clip.specialize({length: factor, bound: mul(factor, cap)}, P1=final)
        clipped = cut.apply(*assumptions).apply(result)
        symbol = f'answer{depth}'
        define(symbol, (*numbers, n), [], (s, v), clipped_graph(final, n, s, v))
        answer = fn(symbol, *numbers, n)
        target = fold_clip(clipped.formula, final, n, answer)
        theorem = clipped.fold(symbol, target).discharge(gamma)
        binders = [(1550, 3906), (1560, 3907), (1570, 3908), (1571, 3909),
                   (531, 3906), (2600, 3910), (2601, 3911), (2602, 3912)]
        emit('export', 'S' if depth == 17 else 'G', theorem.number, symbol,
             list(map(ref, (*numbers, n, cap))), binders)


if __name__ == '__main__':
    directory = Path(sys.argv[1])
    derive(directory)
    with (directory / 'rules.dag').open('w', encoding='ascii') as out:
        for record in records:
            print(json.dumps(record, separators=(',', ':')), file=out)

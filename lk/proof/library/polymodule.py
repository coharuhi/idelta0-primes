"""Small proof modules. An imported target is an explicit assumption
in this stream. Linking discharges it by ordinary cut against the earlier proof.
"""
from pathlib import Path
from binaryring import *


def read_goal(name):
    nodes = [0]
    with open(Path(__file__).parent / 'certs' / (name + '.goal'), encoding='ascii') as f:
        for line in f:
            op, *args = line.split()
            indices = list(map(int, args))
            terms = indices if op == 'v' else [nodes[a] if a > 0 else -nodes[-a] for a in indices]
            if op == 'goal':
                return terms[0]
            nodes.append(W.syntax(op, *terms))
    raise ValueError('incomplete target')

base_names = ['binaryring', 'leading']


class Module:
    def __init__(self):
        self.facts = {}
        self.inputs = []
        for name in base_names:
            p = hyp(read_goal(name))
            self.inputs.append(p.f)
            self.facts[name] = p
        ops, *rules = split(self.facts['binaryring'], 1 + len(arities))
        self.ops, self.rules = ops, dict(zip(arities, rules))
        self.find, self.top = split(self.facts['leading'])

    def calc(self, start=3100):
        return Calc(self.ops, self.rules, start)

    def laws(self, x, a, p):
        return split(law(self.top, x, a, p), 4)

    def prior(self, name):
        f = read_goal(name)
        for p in self.facts.values():
            if f < 0 or W.expr[f][0] != "|":
                break
            assert W.expr[f][:2] == ("|", -p.f)
            f = W.expr[f][2]
        self.inputs.append(f)
        self.facts[name] = hyp(f)
        return self.facts[name]

    def finish(self, p):
        return intros(self.inputs, p)


def link(names):
    facts = [previous(k) for k in base_names]
    for k in names:
        p = previous(k)
        for earlier in facts:
            if p.f < 0 or W.expr[p.f][0] != "|":
                break
            p = use(p, earlier)
        facts.append(p)
    return pack(*facts)

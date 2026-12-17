"""Generate paired derivations of ¬F, G with at most one side formula.

This one construction handles identity, change of binder names and the
transport of equality through compound formulas. The optional side formula
is the same negative equation in every sequent, including both premises of
a conjunction. No cut or contraction is needed in any of these proofs.
"""
import write as W
from . import logic


class Match:
    def __init__(self, formulas, aux, equation=(), open_node=None):
        self.formulas = formulas
        self.aux = aux
        self.eq = equation
        self.open = open_node or (lambda i: W.expr[i])
        self.avoid = 0
        for v in equation:
            self.avoid |= W.masks[v]

    def decompose(self, forms):
        """Return the premiss tuples and the part after their derivations.

        References -1 and -2 denote the first and second child proof here.
        Other references are to the previous steps within this fragment.
        """
        nodes = [self.open(abs(i)) for i in forms]
        op = nodes[0][0]
        if op in ('=', '<', 'R'):
            if self.eq:
                return (), logic.atomic(forms[2], self.eq)
            if forms[0] != forms[1]:
                raise ValueError('literal mismatch')
            return (), logic.atomic(forms[0], ())

        positive = forms[0] > 0
        if not all(n[0] == op and (i > 0) == positive for n, i in zip(nodes, forms)):
            raise ValueError('different logical constructors')
        lo, hi = (0, 1) if positive else (1, 0)
        _, a, b = nodes[lo]
        _, c, d = nodes[hi]
        sign = 1 if positive else -1
        if op == '|':
            first, second = [tuple(sign * n[j] for n in nodes) for j in (1, 2)]
            return (first, second), logic.disjunction(a, b, c, d)

        if op != 'E':
            raise ValueError('expected a logical constructor')
        # Reuse the binder itself when possible. This is crucial on a
        # very long chain of alternating bound names. Otherwise pick a
        # witness outside both sequents and the transport variable.
        z = a
        if a != c or self.avoid & W.masks[a]:
            occupied = self.avoid
            for i in forms:
                occupied |= W.masks[abs(i)]
            z = next(v for v in self.aux if not W.masks[v] & occupied)
        child = tuple(sign * (g if x == z else W.sub(g, x, z)) for _, x, g in nodes)
        return (child,), logic.quantifier(a, b, c, d, z)

    @staticmethod
    def instruction(step, start, children):
        op, *args = step
        k = 2 if op == 'and' else 0 if op in ('id', 'eq') else 1
        for j in range(k):
            i = args[j]
            args[j] = children[-i - 1] if i < 0 else start + i
        return op, *args

    def emit(self):
        stack = [(self.formulas, None)]
        top = []
        while stack:
            forms, steps = stack.pop()
            if steps is None:
                children, steps = self.decompose(forms)
                stack.append((len(children), steps))
                stack.extend((child, None) for child in reversed(children))
            else:
                refs = top[len(top) - forms:]
                del top[len(top) - forms:]
                start = W.proofs
                for step in steps:
                    W.line(*self.instruction(step, start, refs))
                top.append(W.proofs)
        return top[0]

    def seek(self, index, end, size, descend):
        """Look up one ordinary inference without visiting the earlier ones."""
        forms = self.formulas
        while True:
            forms, end = descend(forms, index, end)
            parts, steps = self.decompose(forms)
            start = end - len(steps)
            refs = []
            if parts:
                refs = [start] if len(parts) == 1 else [start - size(parts[1][0]), start]
            if index > start:
                return self.instruction(steps[index - start - 1], start, refs)
            child = int(index > refs[0])
            forms, end = parts[child], refs[child]


def transfer(aux, x, s, t, f):
    return Match((W.sub(f, x, s), W.sub(f, x, t), f), aux, (x, s, t))

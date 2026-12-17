"""Write an actual predicate instance of a proof. There is no substitution rule.
Only the generators that touch an atom need extra proof lines. The ordinary
checker rejects an out-of-scope variable, capture, or unbounded induction."""
import write as W
from pathlib import Path


def copy(name, atom, rename=None, *, directory=None):
    arity = {op: i for i, ops in enumerate(('id refl eq pa ind sum wide', 'w c or ex all', 'and cut'))
           for op in ops.split()}

    def expand(path):
        nodes = [0]
        proofs = [0]

        def remap(i):
            return nodes[i] if i > 0 else -nodes[-i]
        with open(path, encoding='ascii') as f:
            for row in f:
                op, *fields = row.split()
                args = list(map(int, fields))
                if op in ('0', '1', 'v', '+', '*', '=', '<', 'R', 'S', 'G', '|', 'E'):
                    vals = args if op == 'v' else list(map(remap, args))
                    if op == "v" and rename:
                        vals = [rename(args[0])]
                    nodes.append(atom(*vals) if op == 'R' else W.syntax(op, *vals))
                elif op == 'goal':
                    return remap(args[0])
                elif op == 'keep':
                    proofs = [0] + [proofs[i] for i in args]
                elif op == 'end':
                    return proofs[args[0]]
                elif op == 'pa':
                    proofs.append(W.line(op, args[0], *map(remap, args[1:])))
                elif op == 'id':
                    proofs.append(W.identity(remap(args[0])))
                elif op == 'eq' and W.expr[abs(remap(args[3]))][0] not in ('=', '<', 'R', 'S', 'G'):
                    x, s, t, body = map(remap, args)
                    p = W.subst_lemma(x, body, s, t)
                    old, eq = W.sub(body, x, s), W.EQ(s, t)
                    n = W.weak(p, {eq, old}).n
                    if eq == old:
                        n = W.line('w', n, -eq)
                    proofs.append(n)
                else:
                    k = arity[op]
                    proofs.append(W.line(op, *[proofs[i] for i in args[:k]], *map(remap, args[k:])))
    root = (directory or Path(__file__).parent / 'certs') / name
    return W.fact(expand(root.with_suffix('.goal')), expand(root.with_suffix('.lk')))

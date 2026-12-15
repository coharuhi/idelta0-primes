"""Copy an existing LK file into a longer derivation, renumbering references.
This is writer code. The resulting text is checked afresh with check.py.
"""
from pathlib import Path
import write as W


def copy(name):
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
                    nodes.append(W.syntax(op, *vals))
                elif op == 'goal':
                    return remap(args[0])
                elif op == 'keep':
                    proofs = [0] + [proofs[i] for i in args]
                elif op == 'end':
                    return proofs[args[0]]
                elif op == 'pa':
                    proofs.append(W.line(op, args[0], *map(remap, args[1:])))
                else:
                    k = arity[op]
                    proofs.append(W.line(op, *[proofs[i] for i in args[:k]], *map(remap, args[k:])))
        raise ValueError('incomplete proof or goal')
    root = Path(__file__).parent / 'certs' / name
    return W.fact(expand(root.with_suffix('.goal')), expand(root.with_suffix('.lk')))

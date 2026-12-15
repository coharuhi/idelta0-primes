"""Optional proof size optimization. Merge duplicate inferences and remove
unreachable lines between checkpoints. Does not change the proof language."""
import sys

# All the proof arguments precede the syntax arguments.
arity = {op.encode(): n for n, ops in enumerate(('id refl eq pa ind', 'w c or ex all', 'and cut'))
       for op in ops.split()}


def compact(source, target, window=32):
    def write(*fields):
        target.write(b' '.join(fields) + b'\n')
    retained = 0
    while True:
        alias = list(range(retained + 1))
        nodes = [None] * (retained + 1)
        ids = {}
        for line in source:
            op, *args = line.split()
            if op in (b'keep', b'end'):
                alias = [0] + [alias[int(p)] for p in args]
                if op == b'end' or len(ids) >= window * 1600:
                    break
            elif op in arity:
                k = arity[op]
                row = (op, tuple(alias[int(p)] for p in args[:k]), tuple(args[k:]))
                if row not in ids:
                    ids[row] = len(nodes)
                    nodes.append(row)
                alias.append(ids[row])
            else:
                target.write(line)
        else:
            raise ValueError('missing end')
        live = set(alias[1:])
        for i in range(len(nodes) - 1, retained, -1):
            if i in live:
                live.update(nodes[i][1])
        new = {i: str(i).encode() for i in range(1, retained + 1)}
        for i in range(retained + 1, len(nodes)):
            if i in live:
                code, premises, params = nodes[i]
                new[i] = str(len(new) + 1).encode()
                write(code, *(new[p] for p in premises), *params)
        write(op, *(new[p] for p in alias[1:]))
        if op == b'end':
            return
        retained = len(alias) - 1


if __name__ == '__main__':
    with open(sys.argv[1], 'rb') as source, open(sys.argv[2], 'xb') as target:
        compact(source, target, *map(int, sys.argv[3:]))

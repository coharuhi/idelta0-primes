"""Share identical instructions and discard lines unreachable from the conclusion.

This is an untrusted transformation of plain proof text. It introduces no
instructions. Always replay the result against the unchanged external goal.
"""
from array import array
from pathlib import Path
import sys

syntax = set(b'0 1 v + * = < R S G | E'.split())
arity = {name: k for k, ops in enumerate((b'id refl eq pa ind sum wide', b'w c or ex all', b'and cut'))
                   for name in ops.split()}


def references(raw):
    op, *args = raw.split()
    count = arity.get(op, 0)
    fixed = 1 if op in (b'pa', b'v') else 0
    return op, args[:count], args[count:count + fixed], args[count + fixed:]


def compact(src, dest):
    if Path(src).resolve() == Path(dest).resolve():
        raise ValueError('use a new output file')
    declarations = [b'']
    proofs = [b'']
    aliases = array('I', [0])
    memo = {}
    with open(src, 'rb') as data:
        for raw in data:
            op, _, tail = raw.partition(b' ')
            if op in syntax or raw.strip() in (b'0', b'1'):
                declarations.append(raw.strip())
            elif op == b'end':
                root = aliases[int(tail)]
                break
            elif op == b'keep':
                aliases = array('I', [0] + [aliases[int(j)] for j in tail.split()])
            else:
                fields = raw.split()
                for j in range(1, 1 + arity[op]):
                    fields[j] = str(aliases[int(fields[j])]).encode()
                key = b' '.join(fields)
                number = memo.setdefault(key, len(proofs))
                if number == len(proofs):
                    proofs.append(key)
                aliases.append(number)
        else:
            raise ValueError('no end instruction')
    print(len(proofs) - 1, 'distinct proof instructions', flush=True)
    del memo, aliases
    live = bytearray(len(proofs))
    terms = bytearray(len(declarations))
    live[root] = 1
    for i in range(root, 0, -1):
        if not live[i]:
            continue
        op, parents, fixed, refs = references(proofs[i])
        for j in parents:
            live[int(j)] = 1
        for j in refs:
            terms[abs(int(j))] = 1
    for i in range(len(terms) - 1, 0, -1):
        if not terms[i]:
            continue
        for j in references(declarations[i])[3]:
            terms[abs(int(j))] = 1
    numbers = array('I', [0]) * len(terms)
    lines = array('I', [0]) * len(live)

    def remap(j):
        n = int(j)
        return numbers[n] if n > 0 else -numbers[-n]
    with open(dest, 'wb') as out:
        def emit(raw):
            op, parents, fixed, refs = references(raw)
            fields = [op, *(str(lines[int(j)]).encode() for j in parents), *fixed, *(str(remap(j)).encode() for j in refs)]
            out.write(b' '.join(fields) + b'\n')
        k = 0
        for i, yes in enumerate(terms):
            if yes:
                k += 1
                numbers[i] = k
                emit(declarations[i])
        n = 0
        for i, yes in enumerate(live):
            if yes:
                n += 1
                lines[i] = n
                emit(proofs[i])
        out.write(b'end %d\n' % lines[root])
    print(n, 'reachable proof instructions and', k, 'declarations', flush=True)


if __name__ == '__main__':
    compact(*sys.argv[1:])

"""Compile a short transducer for emitting repeated *primitive* proof lines."""
import argparse
import json
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory
from . import sections as S


def compile_blocks(templates, dest, source, mode, index):
    frags, needs = S.build(templates, dest, source, mode, index)
    common = {}
    programs = {}
    interface = sorted(needs[0] | needs[1])
    indices = {k: j for j, k in enumerate(interface)}

    def tree(x):
        op, *args = S.W.expr[x]
        return [op, *args] if op == 'v' else [op, *map(tree, args)]

    with (dest/'ports.json').open('w') as f:
        json.dump([[row[0], row[-4], *map(tree, (*row[1:-4], *row[-3:]))]
                   for row in interface], f)
    # All sections contribute to a common, fixed prefix. No variables
    # standing for earlier proofs are present in its proof instructions.
    for name, p in frags.items():
        local = {}
        numbers = [0]

        def rel(k):
            return numbers[abs(k)] * (1 if k > 0 else -1)

        for row in p.stmts:
            op, *args = row
            if op == 'v' and 4000 <= args[0] <= 4002:
                tag = ('arg', args[0] - 4000)
                shared = False
            elif op == 'take':
                tag = (op, args[0], indices[args[1]])
                shared = False
            elif op == 'input':
                tag = row
                shared = False
            else:
                n = int(op in ('v', 'pa'))
                deps = list(map(rel, args[n:]))
                shared = all(abs(t) < 100000 for t in deps)
                tag = (op, *args[:n], *deps)
            if shared:
                ix = common.setdefault(tag, len(common) + 1)
            else:
                ix = local.setdefault(tag, len(local) + 100001)
            numbers.append(ix)
        print(name, len(local), 'local instructions')
        programs[name] = list(local), [rel(p.result), rel(p.result_form)] + [rel(p.outputs.get(m, 0)) for m in interface]
    if len(common) >= 100000:
        raise ValueError('too many common registers')
    print(len(common), 'common instructions')
    with (dest/'steps.txt').open('w') as f:
        print(len(interface), len(common), file=f)
        for row in common:
            print(*row, file=f)
        for name, (program, outputs) in programs.items():
            print(name, len(program), file=f)
            for row in program:
                print(*row, file=f)
            print(*outputs, file=f)

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('dest', type=Path)
    parser.add_argument('--certs', type=Path, default=Path('certs'))
    parser.add_argument('--arithmetic', type=Path, help='sample a non-nested arithmetic summation')
    parser.add_argument('--mode', choices=('weight', 'instance'), default='instance')
    parser.add_argument('--index', type=int, default=1)
    args = parser.parse_args()
    args.dest.mkdir()
    with TemporaryDirectory() as temporary:
        work = Path(temporary)
        pruner = Path(__file__).resolve().parents[1]/'proof'/'compact_large.cpp'
        tool = work/'prune'
        subprocess.run(['c++', '-std=c++17', '-O3', pruner, '-o', tool], check=True)
        for tag in ('seed', 'grow', 'compose', 'clip', 'seal'):
            shutil.copyfile(args.certs/(tag + '.goal'), work/(tag + '.goal'))
            name = tag + '.lk'
            subprocess.run([tool, args.certs/name, work/name], check=True)
        compile_blocks(work, args.dest, args.arithmetic, args.mode, args.index)


if __name__ == '__main__':
    main()

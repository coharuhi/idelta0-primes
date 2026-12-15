"""Write a compact statement alongside the proof. Final targets are independent."""
from pathlib import Path
import write as W


def write_goal(path, formula):
    seen = {}

    def number(i):
        return seen[i] if i > 0 else -seen[-i]

    # Iterative postorder also handles formulas with thousands of nested binders.
    with Path(path).with_suffix('.goal').open('w', encoding='ascii') as out:
        pending = [abs(formula)]
        while pending:
            i = pending.pop()
            if i in seen:
                continue
            op, *args = W.expr[i]
            if op != 'v':
                children = [abs(a) for a in args if abs(a) not in seen]
                if children:
                    pending.append(i)
                    pending.extend(reversed(children))
                    continue
                args = list(map(number, args))
            seen[i] = len(seen) + 1
            print(op, *args, file=out)
        print('goal', number(formula), file=out)


def finish(path, p):
    W.finish(p)
    print(path, W.total_lines, len(W.expr), flush=True)

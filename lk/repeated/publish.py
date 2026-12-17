"""Export both sides of the specialization check to the body reader."""
from functools import cache
from pathlib import Path
import json
import sys
from wide_depth import WIDE_DEPTH
from . import register_check as r


def publish(formula, graphs, closed):
    # The closed export retains all six quantifiers and the original
    # program names. The open export is a proposal for the body. It must
    # be obtained by an actual proof ending in a cut on the closed export.
    params = [r.h, r.B, r.U, r.b, r.N, r.K]
    renaming = {}
    if not closed:
        for x in params:
            op, u, f = r.nodes[-formula]
            r.need(formula < 0 and op == 'E' and u == x)
            formula = -f
        renaming = {1550: 3906, 1560: 3907, 1570: 3908, 1571: 3909, 531: 3906,
                    2600: 3910, 2601: 3911, 2602: 3912}
    rows = {}

    def put(*row):
        return rows.setdefault(row, len(rows) + 1)

    @cache
    def visit(i, scope=()):
        if i < 0:
            return -visit(-i, scope)
        if i in graphs:
            return put('D', *(visit(x, scope) for x in graphs[i]))
        op, *fields = r.nodes[i]
        if op == 'v':
            for old, fresh in reversed(scope):
                if i == old:
                    return put('v', fresh)
            r.need(not closed)
            return put('a', params.index(i))
        if op == 'E':
            x, g = fields
            old = r.nodes[x][1]
            y = renaming.get(old, old)
            r.need(all(a == x or b != y for a, b in scope))
            return put(op, put('v', y), visit(g, scope + ((x, y),)))
        r.need(op in ('0', '1', '+', '*', '=', '<', 'R', '|'))
        return put(op, *(visit(x, scope) for x in fields))

    target = visit(formula)
    return ''.join(' '.join(map(str, row)) + '\n' for row in rows) + f'result {target}\n'


def check(program, ports, dest):
    checked = r.verify(program, r.interface(json.loads(ports.read_text())))
    for tag, d in [('S', 17), ('G', WIDE_DEPTH)]:
        proved, aliases, costs = checked[d]
        (dest/(tag + '.counts')).write_text(' '.join(map(str, costs)) + '\n', encoding='ascii')
        for closed in (True, False):
            text = publish(proved, aliases, closed)
            name = tag + ('.closed' if closed else '.open')
            (dest/name).write_text(text, encoding='ascii')
            print(name, d, len(text.splitlines()), 'pattern instructions', flush=True)


if __name__ == '__main__':
    check(*map(Path, sys.argv[1:]))

"""Small constructors for the statements only. Each builds LK syntax and LaTeX."""
from dataclasses import dataclass

import check as c


@dataclass(frozen=True)
class Expr:
    node: int
    tex: str


def variable(name, index):
    return Expr(c.make('v', index), name)


def numeral(k):
    if k < 0:
        raise ValueError('negative numeral')
    node = c.zero if k == 0 else c.one
    for _ in range(1, k):
        node = c.plus(node, c.one)
    return Expr(node, str(k))


def power(a, k):
    if k < 1:
        raise ValueError('expected a positive fixed exponent')
    node = a.node
    for _ in range(1, k):
        node = c.mul(node, a.node)
    return Expr(node, rf'{a.tex}^{{{k}}}')


def binary(build, symbol):
    def apply(a, b):
        return Expr(build(a.node, b.node), f'({a.tex} {symbol} {b.tex})')
    return apply


plus = binary(c.plus, '+')
times = binary(c.mul, r'\cdot')
equal = binary(c.eq, '=')
different = binary(lambda x, y: -c.eq(x, y), r'\ne')
lt = binary(c.lt, '<')
le = binary(lambda x, y: -c.lt(y, x), r'\le')
both = binary(c.AND, r'\land')
either = binary(c.OR, r'\lor')


def implies(a, b):
    # Make the end of a quantified antecedent explicit.
    left = f'({a.tex})' if a.tex.startswith((r'\exists', r'\forall')) else a.tex
    return Expr(c.IF(a.node, b.node), rf'({left} \to {b.tex})')


def R(x, y):
    return Expr(c.make('R', x.node, y.node), f'R({x.tex},{y.tex})')


def forall(x, f):
    return Expr(c.ALL(x.node, f.node), rf'\forall {x.tex}\,{f.tex}')


def exists(x, f):
    return Expr(c.make('E', x.node, f.node), rf'\exists {x.tex}\,{f.tex}')


def every(x, limit, f):
    node = forall(x, implies(lt(x, limit), f)).node
    return Expr(node, rf'\forall {x.tex} < {limit.tex}\,{f.tex}')


def some(x, limit, f):
    node = exists(x, both(lt(x, limit), f)).node
    return Expr(node, rf'\exists {x.tex} < {limit.tex}\,{f.tex}')


def abbreviation(name, variable, body):
    # Only the display uses the short name. The goal contains the entire body.
    label = rf'\operatorname{{{name}}}({variable.tex})'
    return Expr(body.node, label), rf'{label} \;:=\; {body.tex}'

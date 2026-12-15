"""Compare the goal files and displayed mathematics with the same LK statements."""
from functools import lru_cache
from pathlib import Path
import re
import sys

import check as c
import statements

root = Path(__file__).resolve().parent
certs = root / 'certs'


def match_goal(path, expected):
    actual, *_ = c.read(path)
    if actual != expected:
        raise ValueError(f'wrong statement in {path}')


def match_page(path):
    blocks = re.findall(r'^\$\$\n(.*?)\n\$\$$', path.read_text(encoding='utf-8'), re.M | re.S)
    if blocks != statements.displays:
        raise ValueError(f'displayed formulas in {path} disagree with statements.py')


def match():
    goals = {name: expr.node for name, expr in statements.goals.items()}
    for name, goal in goals.items():
        match_goal(certs / (name + '.goal'), goal)
    match_page(root / 'STATEMENTS.md')
    print('Matched STATEMENTS.md and all four goal files (WPHP, bound, unbounded, joint).',
          flush=True)
    return goals


def primitive():
    sys.setrecursionlimit(50000)
    c.subst = lru_cache(maxsize=131072)(c.subst)
    goals = match()
    route = c.read(certs / 'route.goal')[0]
    match_goal(certs / 'implication.goal', c.IF(route, goals['joint']))
    for name in ['argument', 'implication']:
        g = c.read(certs / (name + '.goal'))[0]
        _, n, k, m = c.read(certs / (name + '.lk'), g)
        print(name, n, 'primitive inferences,', k, 'bounded induction instances,',
              m, 'declarations', flush=True)
    return route, goals


if __name__ == '__main__':
    primitive()

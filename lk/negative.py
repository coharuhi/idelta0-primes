"""Regression tests. Each malformed input must fail at the intended check."""
import json
from pathlib import Path
import sys
import subprocess
import tempfile

import check as c
from notation import both, exists, forall, implies, le, lt, numeral, plus, power, some
import statements as s
import targets
from targets import certs, root


def reject(label, check, expected):
    try:
        check()
    except ValueError as ex:
        if expected not in str(ex):
            raise
        print('Rejected', label, flush=True)
        return
    raise RuntimeError('accepted ' + label)


def changed_joint(degree=11, cutoff=6, strict=True, require_large=True):
    def witness(x):
        lower = lt(x, s.p) if strict else le(x, s.p)
        return both(lower, s.prime if require_large else s.factors)
    upper = plus(power(s.a, degree), s.one)
    bound = forall(s.a, implies(le(numeral(cutoff), s.a), some(s.p, upper, witness(s.a))))
    unbounded = forall(s.k, exists(s.p, witness(s.k)))
    return both(bound, unbounded).node


def reduction(route, goals):
    # Failure must occur exactly at the final comparison in the reduction.
    path = certs / 'implication.lk'
    with path.open('rb') as f:
        last = sum(1 for _ in f)

    def wrong(label, goal):
        reject(label, lambda: c.read(path, goal), f'{path}:{last}:')

    for label, args in [
        ('exponent ten', dict(degree=10)), ('cutoff five', dict(cutoff=5)),
        ('nonstrict lower bound', dict(strict=False)), ('omitted p>1', dict(require_large=False))
    ]:
        wrong(label, c.IF(route, changed_joint(**args)))
    wrong('omitted WPHP premise in the reduction', goals['joint'])
    wrong('negated WPHP premise', c.IF(-route, goals['joint']))


def main_targets(work, goals, build_checker):
    page = work / 'STATEMENTS.md'
    text = (root / page.name).read_text(encoding='utf-8')
    page.write_text(text.replace(r'x \ne z', 'x = z'), encoding='utf-8')
    reject('wrong displayed collision', lambda: targets.match_page(page), 'displayed formulas')

    checker = build_checker(work)
    proof = work / 'bad.lk'
    proof.write_text('0\nR 1 1\nid 2\nend 1\n')
    goal = certs / 'wphp.goal'

    def fail(label, path, reason, *flags):
        result = subprocess.run([*checker, path, proof, *flags], capture_output=True, text=True)
        if result.returncode != 1 or reason not in result.stderr:
            raise RuntimeError(f'{label} did not fail as expected: {result.stderr}')
        print('Rejected', label, flush=True)

    fail('R in arithmetic mode', certs / 'unbounded.goal', 'oracle letter in arithmetic proof')
    fail('unrelated sequent for WPHP', goal, 'wrong conclusion', '--wphp')
    wrong = work / 'wrong.goal'
    for label, original, replacement in [
        ('n+0 instead of n+n inputs', '+ 1 1', '+ 1 2'),
        ('equality instead of distinct inputs', '| -16 17', '| -16 -17'),
        ('different output variable', 'R 14 7', 'R 14 14')
    ]:
        wrong.write_text(goal.read_text().replace(original, replacement))
        reject(label, lambda: targets.match_goal(wrong, goals['wphp']), 'wrong statement')
        fail(label + ' (C++)', wrong, 'wrong statement of relativized WPHP', '--wphp')

    # Attack the derived rules before the checker reaches the final sequent.
    for rule in ('sum', 'wide'):
        header = '0\n1\nv 100\nv 101\n= 3 4\n'
        proof.write_text(header + f'{rule} 1 1 1 1 1 1 3 3 5\nend 1\n')
        fail(rule + ' with aliased weight variables', goal, 'weight variables', '--wphp')
        proof.write_text(header + f'E 4 5\n{rule} 1 1 1 1 1 1 3 4 6\nend 1\n')
        fail(rule + ' with unbounded weight', goal, 'unbounded input', '--wphp')
        proof.write_text(header + f'v 240\n{rule} 6 1 1 1 1 1 3 4 5\nend 1\n')
        fail(rule + ' with a captured parameter', goal, 'capture by schema binder', '--wphp')

    # A well-formed formula cannot replace the proved conclusion of a fold.
    rows = [json.loads(line) for line in (certs / 'rules.dag').read_text().splitlines()]
    first_hyp = next(row[1] for row in rows if row[0] == 'assume')
    first_fold = next(row for row in rows if row[0] == 'fold')
    first_fold[-1] = first_hyp
    bad_trace = work / 'altered.dag'
    bad_trace.write_text(''.join(json.dumps(row) + '\n' for row in rows))
    result = subprocess.run([sys.executable, root / 'trace_check.py', bad_trace, work],
                            capture_output=True, text=True)
    if result.returncode == 0 or 'definition does not unfold' not in result.stderr:
        raise RuntimeError(f'unexpected fold check result {result.stderr}')
    print('Rejected changed summation derivation', flush=True)

    proof.write_text('v 91\n0\n< 1 2\nE 1 3\nind 1 4\nend 1\n')
    reject('unbounded induction matrix', lambda: c.read(proof, goals['unbounded']), ':5:')


def run(build_checker):
    route, goals = targets.primitive()
    with tempfile.TemporaryDirectory() as work:
        main_targets(Path(work), goals, build_checker)
    reduction(route, goals)

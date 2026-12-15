"""Check the relativized WPHP and its arithmetic application without proof writers."""
import argparse
from pathlib import Path
import subprocess
import sys
import tempfile

import targets
from targets import root, certs


def build_checker(directory):
    subprocess.run([sys.executable, root / 'trace_check.py', certs / 'rules.dag', directory],
                   check=True)
    verifier = directory / 'verify'
    subprocess.run(['g++', '-std=c++17', '-Wall', '-Wextra', '-Wpedantic', '-O3',
                    root / 'prime_verify.cpp', '-o', verifier], check=True)
    return [verifier, directory / 'S.rule', directory / 'G.rule']


def replay(names, proof=None, python=False):
    with tempfile.TemporaryDirectory() as work:
        checker = None
        for name in names:
            stem = 'wphp' if name == 'wphp' else 'unbounded'
            goal = certs / (stem + '.goal')
            path = proof or certs / (stem + '.lk')
            if not path.is_file():
                raise SystemExit(f'Missing {path}. Run python3 prove.py --emit first.')
            print(f'Checking {name} with {path.name}', flush=True)
            if python:
                subprocess.run([sys.executable, root / 'replay_shared.py', goal, path], check=True)
            else:
                if checker is None:
                    checker = build_checker(Path(work))
                flags = ['--wphp'] if name == 'wphp' else []
                subprocess.run([*checker, goal, path, *flags], check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('stage', nargs='?', choices=[
        'all', 'wphp', 'primes', 'full', 'targets', 'primitive', 'negative',
        'definitions', 'python', 'wphp-python'],
        help='default: both proofs. "full" and "python" retain the original prime modes.')
    parser.add_argument('--proof', type=Path, help='alternative certificate for one replay')
    args = parser.parse_args()
    stage = args.stage or ('primes' if args.proof else 'all')
    if args.proof and stage not in ('wphp', 'primes', 'full', 'python', 'wphp-python'):
        parser.error('--proof requires a single proof replay')
    if stage == 'negative':
        import negative
        return negative.run(build_checker)
    if stage == 'primitive':
        return targets.primitive()
    targets.match()
    if stage == 'targets':
        print('Statements only. No proof inferences replayed.')
        return
    if stage == 'definitions':
        with tempfile.TemporaryDirectory() as d:
            return subprocess.run([sys.executable, root / 'trace_check.py', certs / 'rules.dag', d],
                                  check=True)
    if stage == 'all':
        return replay(['wphp', 'primes'])
    name = 'wphp' if stage in ('wphp', 'wphp-python') else 'primes'
    replay([name], args.proof, python=stage in ('python', 'wphp-python'))


if __name__ == '__main__':
    main()

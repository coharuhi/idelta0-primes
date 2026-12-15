"""Generate and check the proofs offline. Keep the emitted text only on request."""
import argparse
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

import build
from build import ROOT

TEMPLATES = ('prefix/seed', 'prefix/grow', 'prefix/clip', 'summation/compose', 'summation/seal')
ARITHMETIC = ('logarithms/log_total_full', 'logarithms/log_rules_full',
              'amplification/restrict', 'amplification/product_step')
WPHP = 'doubling/doubling_full'
TARGETS = ('wphp', 'bound', 'unbounded', 'joint')


def roots(stage):
    result = []
    if stage in ('all', 'wphp', 'rules'):
        result.extend(TEMPLATES)
    if stage in ('all', 'reduction'):
        result.extend(ARITHMETIC)
    if stage in ('all', 'wphp'):
        result.append(WPHP)
    return result


def run(directory, *args):
    subprocess.run([sys.executable, '-E', '-B', *args], cwd=directory, check=True)


def install(paths, dest):
    """Export only completed files. A partial write cannot replace a prior result."""
    dest.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=dest) as tmp:
        for path in paths:
            staged = Path(tmp) / path.name
            shutil.copyfile(path, staged)
            staged.replace(dest / path.name)
            print('Wrote', dest / path.name, flush=True)


def workspace(work, stage):
    """Use a fresh certs directory, even if a previous run kept its outputs."""
    driver = work / 'application'
    certs = driver / 'certs'
    certs.mkdir(parents=True)
    for path in [*ROOT.glob('*.py'), ROOT / 'prime_verify.cpp', ROOT / 'spare',
                 ROOT / 'STATEMENTS.md']:
        shutil.copyfile(path, driver / path.name)
    for name in TARGETS:
        shutil.copyfile(ROOT / 'certs' / (name + '.goal'), certs / (name + '.goal'))
    for lemma in roots(stage):
        if lemma == WPHP:
            # Always check against the independent target above.
            (work / (lemma + '.lk')).rename(certs / 'wphp.lk')
        else:
            for ext in ('.goal', '.lk'):
                path = work / (lemma + ext)
                path.rename(certs / path.name)
    return driver


def finish(work, stage, emit):
    driver = workspace(work, stage)
    certs = driver / 'certs'
    if stage in ('all', 'wphp', 'rules'):
        run(driver, 'derive_rules.py', 'certs')
    if stage in ('all', 'reduction'):
        run(driver, 'generate.py', 'certs/argument.lk')
        run(driver, 'instantiate.py', 'certs/implication.lk')
        # The reduction's premise is an explicit, independently saved formula.
        shutil.copyfile(ROOT / 'certs/route.goal', certs / 'route.goal')
        run(driver, 'verify.py', 'primitive')
    if stage == 'all':
        run(driver, 'concrete.py', 'certs/route.lk', 'certs/wphp.lk')
        if (certs / 'route.goal').read_bytes() != (ROOT / 'certs/route.goal').read_bytes():
            raise ValueError('The WPHP instance differs from the reduction premise')
        # Preserve the independent unboundedness target.
        run(driver, 'assemble.py', 'certs/route.lk', 'certs/result.lk')
        if (certs / 'result.goal').read_bytes() != (certs / 'unbounded.goal').read_bytes():
            raise ValueError('The final proof writer emitted a different goal')
        (certs / 'result.lk').rename(certs / 'unbounded.lk')
        (certs / 'result.goal').unlink()
        (certs / 'route.lk').unlink()
    if stage != 'reduction':
        run(driver, 'verify.py', 'definitions' if stage == 'rules' else stage)
    if emit:
        targets = {name + '.goal' for name in (*TARGETS, 'route')}
        install(sorted(p for p in certs.iterdir() if p.name not in targets), ROOT / 'certs')


def positive(value):
    count = int(value)
    if count < 1:
        raise argparse.ArgumentTypeError('expected a positive worker count')
    return count


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('stage', nargs='?', default='all',
                        choices=('all', 'wphp', 'rules', 'reduction'))
    parser.add_argument('--jobs', '-j', type=positive, default=3, help='maximum concurrent writers')
    parser.add_argument('--emit', action='store_true', help='save generated files under certs/')
    select = parser.add_mutually_exclusive_group()
    select.add_argument('--list', action='store_true', help='list available proof modules')
    select.add_argument('--lemma', metavar='CHAPTER/NAME',
                        help='generate one module for inspection under certs/ (no replay)')
    args = parser.parse_args()
    if args.list:
        for name in sorted(build.read_theories()[0]):
            print(name)
        return
    if args.lemma and args.lemma not in build.read_theories()[0]:
        parser.error('unknown proof module, use --list to see the choices')
    with tempfile.TemporaryDirectory(prefix='lk-') as tmp:
        work = Path(tmp).resolve()
        if args.lemma:
            build.build([args.lemma], work, args.jobs)
            folder = ROOT / 'certs' / args.lemma.split('/')[0]
            install([work / (args.lemma + ext) for ext in ('.goal', '.lk')], folder)
            print('Generated one module for inspection. No inference check was requested.')
            return
        build.build(roots(args.stage), work, args.jobs)
        finish(work, args.stage, args.emit)


if __name__ == '__main__':
    main()

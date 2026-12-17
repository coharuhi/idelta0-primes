"""Prepare a separate depth-39 build without touching the original proof."""
import argparse
from pathlib import Path
import shutil

ROOT = Path(__file__).resolve().parents[1]


def prepare(dest):
    dest.mkdir()
    for path in [*ROOT.glob('*.py'), ROOT/'prime_verify.cpp', ROOT/'spare', ROOT/'STATEMENTS.md']:
        shutil.copyfile(path, dest/path.name)
    for folder in ('proof', 'repeated'):
        shutil.copytree(ROOT/folder, dest/folder, ignore=shutil.ignore_patterns('__pycache__'))
    goals = dest/'certs'
    goals.mkdir()
    for name in ('wphp', 'bound', 'joint', 'unbounded', 'route'):
        goal = name + '.goal'
        shutil.copyfile(ROOT/'certs'/goal, goals/goal)
    (dest/'wide_depth.py').write_text('WIDE_DEPTH = 39\n', encoding='ascii')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('directory', type=Path, help='choose a new directory outside proof/ and repeated/')
    options = parser.parse_args()
    where = options.directory.resolve()
    if any(ROOT/folder in where.parents for folder in ('proof', 'repeated')):
        parser.error('choose a directory outside proof/ and repeated/')
    prepare(where)

"""Reproduce the smaller literal proofs, from an otherwise clean lk directory."""
from pathlib import Path
import subprocess
import sys


def run(*args):
    print(sys.executable,*args,flush=True)
    subprocess.run([sys.executable,*args],check=True)


def rebuild():
    for lemma in ('curves/tape','capacity/product','slots/ranks','capacity/square'):
        run('prove.py','--lemma',lemma)
    run('prove.py','reduction','--emit')
    run('prove.py','rules','--emit')
    Path('certs/narrow').mkdir(exist_ok=True)
    for task in (
        'primitive','tiny','rel frame','rel size','rel 128',
        'conditional lift','conditional argument','conditional gap',
        'conditional logs','conditional square','conditional finite_logs 128','conditional finite',
        'curve','packing','martingale','predict','avoid','linear','linear weighted','paired','choices','means','room','room link','scale','factor','fromframe','fromframe link','decay','decay link',
        'walk','room walk','factor walk','fromframe walk','jump','product','lifts','interval 15',
        'audit interval','padding','quarters','shear_test','field_test','stripes 13','audit stripes',
        'matrix 13','audit matrix','sampler 13','audit sampler','detect 13','audit detect',
        'localtree 13','audit localtree','canonical 13','audit canonical',
        'quadratics','audit quadratics','fromframe 512','anchor_room','anchor_room link',
        'audit anchor_room','anchor_parameters','anchor_parameters link','audit anchor_parameters',
        'anchor_tree','audit anchor_tree','check_math','audit'
    ):
        run('-m',*('leanless.'+task).split())


if __name__=='__main__':rebuild()

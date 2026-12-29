"""Rebuild just the self-contained anchor certificates from a clean LK checkout."""
from pathlib import Path
from leanless.rebuild import run

def rebuild():
    for lemma in ('curves/tape','capacity/product','slots/ranks','capacity/square','alignment/blocks_at','slots/halves','panels/rankslots','masks/xormask','alignment/commute','summation/seedcost','permutations/seedlength'):
        run('prove.py','--lemma',lemma)
    run('prove.py','reduction','--emit')
    run('prove.py','rules','--emit')
    Path('certs/narrow').mkdir(exist_ok=True)
    for task in ('primitive','tiny','rel frame','rel size','rel 128','fromframe 512',
            'anchor_room','anchor_room link','audit anchor_room',
            'anchor_parameters','anchor_parameters link','audit anchor_parameters',
            'anchor_tree','audit anchor_tree','anchor_tree callers','audit anchor_caller','three_trees','audit anchor_trio','paid','audit anchor_paid','paid separate','audit anchor_separate','quadratics','audit quadratics','padding','quarters','folds','folds reveals','cyclic','widths','widths positions','conditioning',
            'audit padding quarters folds reveals cyclic widths positions conditioning','stripes 13','audit stripes','update','anchor_tests','field_test'):
        run('-m',*('leanless.'+task).split())

if __name__=='__main__':rebuild()

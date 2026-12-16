"""Compose open LK proofs using bounded definitions and substitution."""
from pathlib import Path
from bounded_syntax import *
import open_lk

# A theorem is a derivation under an explicit finite set of hypotheses.
# The only way to import a theorem from disk is to replay a primitive stream.
class Judgment(NamedTuple):
    hyps:frozenset
    conclusion:int

def assume(f):
    need(check_sort(f,'formula'),'assumption')
    return Judgment(frozenset({f}),f)
def discharge(proof,*hs):
    f=proof.conclusion
    for h in reversed(hs):f=imp(h,f)
    return Judgment(proof.hyps.difference(hs),f)
def apply(rule,*proofs):
    hs,f=rule
    for p in proofs:
        need(f>0 and nodes[f][:2]==('|',-p.conclusion),'modus ponens mismatch')
        hs=hs|p.hyps
        f=nodes[f][2]
    return Judgment(hs,f)
def specialize(proof,terms=None,graphs=None):
    # Requiring closed hypotheses simplifies parameter and eigenvariable hygiene.
    need(not proof.hyps,'first discharge hypotheses')
    return Judgment(frozenset(),replace(proof.conclusion,terms,graphs))
def fold(proof,sym,target):
    need(check_sort(target,'formula') and unfold(target,sym)==proof.conclusion,'definition does not unfold')
    return Judgment(proof.hyps,target)
def open_forall(proof,x):
    f=proof.conclusion
    need(not proof.hyps and f<0 and nodes[-f][:2]==('E',x),'universal prefix')
    return Judgment(frozenset(),-nodes[-f][2])
@cache
def import_formula(i):
    if i<0:return -import_formula(-i)
    op,*args=open_lk.nodes[i]
    if op=='v':return V(args[0])
    if op in parameters:return call(fn(op),*map(import_formula,args))
    return make(op,*map(import_formula,args))
def load(stem):
    g=open_lk.read(stem.with_suffix('.goal'))[0]
    _,count,inductions,_=open_lk.read(stem.with_suffix('.lk'),g)
    print(stem.name,count,'primitive inferences',inductions,'bounded inductions',flush=True)
    return Judgment(frozenset(),import_formula(g))

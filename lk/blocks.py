"""Introduce a list of bounded existential witnesses."""
import write as W
from write import give, show, sub

def be_inside(target,t):
    _,var,body=W.expr[target]
    _,_,neg=W.expr[-body]
    return sub(-neg,var,t)
def intro_exists(goal,args,proof):
    if not args:
        assert goal==proof.f,('not the right body',show(goal),show(proof.f))
        return proof
    (t,lt),*rest=args
    return give(goal,t,lt,intro_exists(be_inside(goal,t),rest,proof))

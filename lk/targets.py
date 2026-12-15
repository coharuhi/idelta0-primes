"""An independent specification of primality, the two sentences, and their conjunction."""
from pathlib import Path
from functools import lru_cache
import sys
import check as c
root=Path(__file__).resolve().parent
certs=root/'certs'
def variable(n):return c.make('v',n)
def succ(x):return c.plus(x,c.one)
def exists(x,f):return c.make('E',x,f)
def some(x,b,f):return exists(x,c.AND(c.lt(x,b),f))
def every(x,b,f):return c.ALL(x,c.IF(c.lt(x,b),f))
def witness(n,p,strict=True,require_large=True):
    d,t=variable(3320),variable(3319)
    divides=some(t,succ(p),c.eq(p,c.mul(d,t)))
    trivial=c.OR(c.eq(d,c.one),c.eq(d,p))
    factors=every(d,succ(p),c.IF(divides,trivial))
    prime=c.AND(c.lt(c.one,p),factors) if require_large else factors
    return c.AND(c.lt(n,p) if strict else -c.lt(p,n),prime)
def goals(degree=11,cutoff=6,strict=True,require_large=True):
    a,p,n=map(variable,[3015,3016,3017])
    power=a
    for _ in range(degree-1):power=c.mul(power,a)
    threshold=c.one
    for _ in range(cutoff-1):threshold=succ(threshold)
    bound=c.ALL(a,c.IF(-c.lt(a,threshold),some(p,succ(power),witness(a,p,strict,require_large))))
    unbounded=c.ALL(n,exists(p,witness(n,p,strict,require_large)))
    return {'unbounded':unbounded,'bound':bound,'joint':c.AND(bound,unbounded)}
def save(goal,destination):
    # Number each expression in postorder. The parser later ignores this numbering.
    seen={}
    with destination.open('w',encoding='ascii') as out:
        def visit(t):
            if t<0:return -visit(-t)
            if t in seen:return seen[t]
            op,*args=c.nodes[t]
            vals=args if op=='v' else list(map(visit,args))
            seen[t]=len(seen)+1
            print(op,*vals,file=out)
            return seen[t]
        number=visit(goal)
        print('goal',number,file=out)
def match():
    targets=goals()
    for name,g in targets.items():
        if c.read(certs/(name+'.goal'))[0]!=g:raise ValueError('incorrect target '+name)
    print('Both prime statements and the joint goal match the arithmetic specification.',flush=True)
    return targets
def primitive():
    sys.setrecursionlimit(50000)
    c.subst=lru_cache(maxsize=131072)(c.subst)
    targets=match()
    route=c.read(certs/'route.goal')[0]
    f=c.IF(route,targets['joint'])
    if c.read(certs/'implication.goal')[0]!=f:raise ValueError('incorrect reduction')
    for name in ['argument','implication']:
        g=c.read(certs/(name+'.goal'))[0]
        _,n,k,m=c.read(certs/(name+'.lk'),g)
        print(name,n,'primitive inferences,',k,'bounded induction instances,',m,'declarations',flush=True)
    return route,targets
if __name__=='__main__':primitive()


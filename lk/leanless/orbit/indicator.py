"""An unconditional arithmetic counting graph for a section of R.
The exponent is fixed at 256 or 192. The tape parameters are
existentially quantified and the proof includes their construction.
"""
from leanless.orbit.logspace import *


def count(short=False):
    start('count')
    W.out.name=path('count')
    X,H,a=vs(1900,2)+[V(1930)]
    O,Z=W.O,W.Z
    def pulse(t,v):
        return AND(IF(R(t,a),EQ(v,O)),IF(-R(t,a),EQ(v,Z)))
    core=specialize.copy('weights',pulse,directory=ROOT)
    conditions,read=open_n(at(core,X,H,O),3)
    # Positivity of H gives 1 <= H^65536.
    lower=positive_double(O,pa(6),32 if short else 64)
    for _ in range(3): lower=product(lower,lower)
    p=lt_le(lower,conditions[2])
    for _ in range(16):p=product(p,p)
    limit=D.factor(p,O)
    limit=right(pa(10,squares(H,16)),limit)
    t,v,x,y=map(V,[1550,1560,1570,1571])
    target=E(v,pulse(t,v))
    hit=R(t,a)
    def have(pr):
        val=pair(intro(hit,refl(O)),intro(-hit,absurd(pr,hyp(-hit),EQ(O,Z))))
        return choose(target,O,val)
    def miss(pr):
        val=pair(intro(hit,absurd(pr,hyp(hit),EQ(Z,O))),intro(-hit,refl(Z)))
        return choose(target,Z,val)
    total=gen(t,decide(hit,have,miss))
    a1,a0=split(hyp(pulse(t,x)))
    b1,b0=split(hyp(pulse(t,y)))
    def yes(pr):return left(flip(use(a1,pr)),pa(15,O))
    def no(pr):return left(flip(use(a0,pr)),pa(5,O))
    bound=gens([t,x],intro(pulse(t,x),decide(hit,yes,no)))
    def same(i,j):return lambda pr:trans(use(i,pr),flip(use(j,pr)))
    fun=gens([t,x,y],intros([pulse(t,x),pulse(t,y)],decide(hit,same(a1,b1),same(a0,b0))))
    result=apply(read,limit,total,bound,fun)
    finish(close([X,H,a],conditions,result))


if __name__=='__main__':
    packed.install()
    import sys
    count('--short' in sys.argv)

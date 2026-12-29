"""One fixed bounded graph for all the interval assertions.  Minimise on
the final sampler predicate only.  The unbounded quantifiers in the five
consequences never enter the induction formula.
"""
from functools import cache
from common import *
from leanless.clock import law
from leanless.tiny import vs

def least_state(done,q,states):
    import base
    base.Z,base.O=W.Z,W.O
    _,p,body=W.expr[done.f]
    valid=-W.expr[-body][2]
    r=V(2298)
    def test(t):return sub(valid,p,t)
    least=AND(test(q),Ball(r,states,IF(test(r),LE(q,r))))
    goal=Bex(q,states,least)
    def produce(lq,data):
        def send(z,lz,tz,at):
            tr=hyp(test(r))
            lr=hyp(LT(r,states))
            small=intro_all([(r,states)],intro(tr.f,at(r,lr,tr)))
            return give(goal,z,lz,pair(tz,small))
        return base.extremum(test,states,q,lq,data,send)
    return get(done,q,produce)


def transport(built,q,lq,choice,states):
    from leanless import interval as I
    from leanless.fastsum import change
    r=V(2297)
    l,a,u,v,w=vs(1930,5)
    points=[(l,a,u),(l,a,v),(l,W.O,I.c),(l,W.O,W.Z),(add(l,a),a,v),
            (l,twice(a),w),(W.Z,I.n,v)]
    table={}
    dest={}
    good,sm=split(choice)
    for args in points:
        old=I.position(*args)
        new=Bex(q,states,AND(choice.f,old))
        def recover(lr,data):
            other,pos=split(data)
            valid,le=split(other)
            eq=D.anti(law(le,q,lq,good),law(sm,r,lr,valid))
            return rw(eq,lambda s:sub(old,q,s),pos)
        table[new,old]=get(hyp(new),r,recover)
        table[old,new]=give(new,q,lq,pair(choice,hyp(old)))
        dest[old]=new
        dest[-old]=-new
    @cache
    def replace(f):
        if f in dest:return dest[f]
        if not W.masks[abs(f)]&W.masks[q]:return f
        if f<0:return -replace(-f)
        op,x,y=W.expr[f]
        assert op in ('E','|')
        return W.syntax(op,replace(x),replace(y))
    return change(built,replace(built.f),table)


if __name__=='__main__':
    import sys
    from leanless import localtree
    sys.setrecursionlimit(50000)
    localtree.main(int(sys.argv[1]) if len(sys.argv)>1 else 2,True)

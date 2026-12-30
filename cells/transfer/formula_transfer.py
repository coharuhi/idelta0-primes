"""Lift local derivations through common logical structure, emitting only LK."""
from short import *


def transfer(source,target,leaf,bounds=False):
    """leaf(a,b) can derive b from the hypothesis a or return None to descend."""
    @cache
    def move(a,b):
        if a==b:return hyp(a)
        site=leaf(a,b)
        if site is not None:return check(b,site)
        assert a*b>0
        if bounds and a<0 and W.expr[-a][0]=='|':
            # A bounded witness supplies its own bound to the proof below.
            _,x,y=W.expr[-a]
            _,u,v=W.expr[-b]
            left=proj(hyp(a),0)
            first=cut(left,move(-x,-u))
            second=cut(proj(hyp(a),1),move(-y,-v))
            return pair(first,cut(first,cut(left,second)))
        if a<0:return W.contrapose(move(-b,-a),-b)
        op,x,y=W.expr[a]
        op2,u,v=W.expr[b]
        assert op==op2 and op in ('|','E'),(op,op2,x,u,y,v)
        if op=='|':
            return cases(hyp(a),ors(move(x,u),v),ors(move(y,v),u,False))
        assert x==u
        return W.unpack(hyp(a),x,lambda h:W.choose(b,x,cut(h,move(y,v))))
    return check(target,move(source,target))

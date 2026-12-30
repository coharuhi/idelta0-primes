"""One prescribed bit per dyadic split. At most one hole survives
in each interval of width Q, for an arbitrary table of prescriptions.
"""
from minimum import least
from padded_rows import Arithmetic
from xor_shift import *


def interval(h,t,c):
    return AND(LE(mul(t,c),h),LT(h,mul(t,suc(c))))


def small(h,t,c,positive,inside):
    return D.bounded_succ(le_le(D.factor(positive,c),proj(inside,0)))


class Survivors:
    def __init__(self,C,Q,base):
        self.C,self.Q,self.base=C,Q,base

    def choose(self,y,t,c):
        return R(add(self.base,add(mul(y,self.Q),t)),c)

    def split_rule(self,y,h,t):
        c=V(7651)
        bit=self.choose(y,t,c)
        either=AND(IF(bit,interval(h,t,suc(twice(c)))),IF(-bit,interval(h,t,twice(c))))
        return Ball(c,suc(h),IF(interval(h,twice(t),c),either))

    def kept(self,y,h,limit):
        t=V(7650)
        return Ball(t,limit,IF(dy(t),self.split_rule(y,h,t)))

    def unit(self,y,h):
        t=V(7650)
        bad=lt_le(hyp(LT(t,W.O)),one_le(proj(hyp(dy(t)),0)))
        skip=absurd(bad,pa(15,t),self.split_rule(y,h,t))
        return intro_all([(t,W.O)],intro(dy(t),skip))

    def separate(self,bits,limit=None):
        Q=self.Q if limit is None else limit
        y,x,z,c=vs(7652,4)
        scale,label=vs(7656,2)
        t,u,r=vs(7658,3)
        top,first,second,lo,hi=given([dy(Q),self.kept(y,x,Q),self.kept(y,z,Q),
                                      interval(x,Q,c),interval(z,Q,c)])
        def same_block(p):
            match=AND(interval(x,p,label),interval(z,p,label))
            return Bex(label,suc(x),match)
        def common(p):return AND(dy(p),same_block(p))
        start=Bex(scale,suc(Q),common(scale))
        one=give(same_block(Q),c,small(x,Q,c,proj(top,0),lo),pair(lo,hi))
        witness=give(start,Q,next_gt(Q),pair(top,one))
        def minimum(lt,both,no):
            at_t,found=split(both)
            positive=proj(at_t,0)
            def same(_,data):
                a,b=split(data)
                def unit(e):
                    def identify(h,p):
                        low,up=split(rw(flip(e),lambda v:interval(h,v,u),p))
                        left0=left(eq1(u),low)
                        right0=D.from_succ(h,u,H(eq1(suc(u)),up))
                        return D.anti(right0,left0)
                    return trans(identify(x,a),flip(identify(z,b)))
                def large(gt):
                    def half(_,e):
                        pr,lr=bits.halve(t,r,gt,e)
                        child=bits.half(r,pr,rw(flip(e),dy,at_t))
                        lrQ=lt_le(lr,D.from_succ(t,Q,lt))
                        def split_at(h,old,keep):
                            high=rw(flip(e),lambda v:interval(h,v,u),old)
                            rule=use(inst(keep,r,lrQ),child)
                            return use(inst(rule,u,small(h,t,u,positive,old)),high)
                        left0=split_at(x,a,first)
                        right0=split_at(z,b,second)
                        def selected(index,bit):
                            value=twice(u) if index else suc(twice(u))
                            xx=use(proj(left0,index),bit)
                            zz=use(proj(right0,index),bit)
                            lab=give(same_block(r),value,small(x,r,value,pr,xx),pair(xx,zz))
                            clash=give(-no.f,r,lr,pair(child,lab))
                            return absurd(clash,no,EQ(x,z))
                        return decide(self.choose(y,r,u),lambda p:selected(0,p),lambda p:selected(1,p))
                    return get(bits.split_length(t,at_t,gt),r,half)
                return with_le(one_le(positive),large,unit)
            return get(found,u,same)
        result=least(witness,t,minimum)
        return close([y,x,z,c],[top,first,second,lo,hi],result)


def prove(directory,path):
    setup(path)
    W.subst_lemma=cache(W.subst_lemma)
    P.init()
    C=Arithmetic()
    Q,base=vs(7661,2)
    s=Survivors(C,Q,base)
    finish(gens([Q,base],s.separate(Bits(C))))


if __name__=='__main__':prove(*sys.argv[1:])

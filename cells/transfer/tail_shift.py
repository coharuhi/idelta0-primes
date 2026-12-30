"""An XOR comparison with a final segment, using its closed-form count."""
from xor_shift import *
from reward import difference


class Tail:
    """The reading at t is the number of i<t with c<=i. It is at most t."""
    def __init__(self,C,c):
        self.C,self.c=C,c
        t,v=vs(7526,2)
        target=Bex(v,suc(t),self.graph(t,v))
        def below(lt):
            graph=branch(lt.f,EQ(W.Z,W.Z),EQ(add(c,W.Z),t),lt,refl(W.Z))
            return give(target,W.Z,at(D.zgt,t),graph)
        def above(le):
            def got(z,e):
                lz=D.bounded_succ(right(e,right(pa(3,z,c),D.in_sum(z,c))))
                graph=branch(-le.f,EQ(z,W.Z),e.f,le,e)
                return give(target,z,lz,graph)
            return difference(le,v,got)
        self.total=gen(t,decide(LT(t,c),below,above))

    def graph(self,t,v):
        c=self.c
        return AND(IF(LT(t,c),EQ(v,W.Z)),IF(LE(c,t),EQ(add(c,v),t)))

    def given(self,t,v):return v,hyp(LT(v,suc(t))),hyp(self.graph(t,v))

    def empty(self,t,weak,A):
        v,_,graph=A
        def exact(e):
            eq=use(proj(graph,1),same_le(flip(e)))
            return cancel_left(combine(eq,e,flip(pa(1,self.c))),v,W.Z)
        return with_le(weak,lambda lt:use(proj(graph,0),lt),exact)

    def zero(self,A):return self.empty(W.Z,pa(5,self.c),A)

    def step(self,t,limit,now,before,inc):
        c=self.c
        y,_,new=now
        x,_,old=before
        u,_,flag=inc
        def early(lt):
            a=use(proj(old,0),lt)
            b=self.empty(suc(t),D.discard(t,c,lt),now)
            off=use(proj(flag,1),lt)
            return combine(b,flip(a),flip(pa(1,x)),lift(flip(off),lambda s:add(x,s)))
        def late(le):
            a=use(proj(old,1),le)
            b=use(proj(new,1),le_le(le,weak_lt(next_gt(t))))
            on=use(proj(flag,0),le)
            eq=combine(b,lift(flip(a),suc),pa(2,c,x,W.O))
            return trans(cancel_left(eq,y,suc(x)),lift(flip(on),lambda s:add(x,s)))
        return decide(LT(t,c),early,late)


class TailTransfer(Transfer):
    def target(self,c):return Tail(self.C,c)
    def reached(self,c,d):return LE(c,d)

    def move_target(self,eq,value):
        v,b,g=super().move_target(eq,value)
        return v,rw(eq,lambda t:LT(v,suc(t)),b),g

    def bound(self):
        n,m,src,c=self.n,self.m,self.src,self.dst
        small=hyp(LE(c,n))
        point=hyp(self.points(n,m,src,c))
        power=hyp(dy(n))
        comparison=apply(at(self.lemma(),n,m,src,c),self.fits,power,point)
        x,y=vs(7528,2)
        X=self.F.given(n,x)
        def result(Y):
            le=take(comparison,X,Y)
            eq=use(proj(Y[2],1),small)
            return self.C.derive(add(x,c),n,le,same_le(eq))
        total=read([(self.G,n,y)],result)
        return close([n,m,src,c],[self.fits,power,small,point],claim([X],total))


def prove(C):
    k=V(7237)
    laws=C.sum('shifted row',[k],pa(15,C.below()),Indicator(C,lambda i:R(k,i)))
    interval=TailTransfer(C,Bits(C),C.family(laws))
    return pair(laws,interval.bound())


if __name__=='__main__':export(prove,*sys.argv[1:])

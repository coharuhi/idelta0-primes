"""One bounded arithmetic bit formula for every witness spelling a selected word."""
from leanless.smooth.tools import *
from leanless.linear import isdigit
from leanless import tiny as Y


class Spelling:
    def __init__(self,frame,m,Q):
        self.T=frame
        self.m=m
        self.Q=Q

    def shape(self,y,x):
        return OR(isdigit(y,x,False),isdigit(y,x,True))

    def valid(self,s,w):
        t,x,y=vs(180,3)
        f=self.T.read
        step=some([(x,self.Q),(y,self.Q)],conj(f(s,t,x),f(s,suc(t),y),self.shape(y,x)))
        return AND(f(s,self.m,w),Ball(t,self.m,step))

    def bit(self,w,i):
        s,x,y=vs(183,3)
        f=self.T.read
        return some([(s,self.T.size),(x,self.Q),(y,self.Q)],
              conj(self.valid(s,w),f(s,i,x),f(s,suc(i),y),isdigit(y,x,True)))

    def prove(self):
        T,m,Q=self.T,self.m,self.Q
        Z,O=W.Z,W.O
        Y.two=twice(O)
        Y.O,Y.Z=O,Z
        qroom=hyp(LT(Q,T.b))
        height=hyp(LE(m,T.h))
        s,t,w,x,y,u,v,a,b,i,d=vs(190,11)
        ls,lt,lw,lx,ly,lu,lv,la,lb=given([LT(s,T.size),LT(t,T.size)]+[LT(z,Q) for z in [w,x,y,u,v,a,b]])
        vs0,vt0=hyp(self.valid(s,w)),hyp(self.valid(t,w))
        end,olds=split(vs0)
        end0,oldt=split(vt0)
        f=T.read
        def fit(p):return lt_trans(p,qroom)
        def unique(ls,hi,lx,ly,r,p):
            return T.same(ls,under(le_le(hi,height)),fit(lx),fit(ly),r,p)
        def I(d):
            return Ball(i,suc(m),IF(LE(m,add(i,d)),every([(x,Q),(y,Q)],
                         chain(f(s,i,x),f(t,i,y),EQ(x,y)))))
        def close0(d,p):
            return intro_all([(i,suc(m))],intro(LE(m,add(i,d)),intro_all([(x,Q),(y,Q)],intros([f(s,i,x),f(t,i,y)],p))))
        top=D.from_succ(i,m,hyp(LT(i,suc(m))))
        def final(eq):
            a=rw(flip(eq),lambda j:f(s,j,w),end)
            b=rw(flip(eq),lambda j:f(t,j,w),end0)
            p=unique(ls,top,lx,lw,hyp(f(s,i,x)),a)
            q=unique(lt,top,ly,lw,hyp(f(t,i,y)),b)
            return trans(p,flip(q))
        start=close0(Z,final(D.anti(top,right(pa(1,i),hyp(LE(m,add(i,Z)))))))

        def halves(x,z,y):
            def side(i0,i1):
                def args(k,p):
                    a=O if k else Z
                    b=at(D.gt,O) if k else at(D.zgt,O)
                    e=hyp(isdigit(y,p,k))
                    return a,b,e if k else trans(e,flip(pa(1,twice(p))))
                u,lu,e=args(i0,x)
                v,lv,g=args(i1,z)
                return Y.unique_digit(y,x,u,z,v,lu,lv,e,g)[0]
            def case(k):
                return cases(hyp(self.shape(y,z)),side(k,False),side(k,True))
            return cases(hyp(self.shape(y,x)),case(False),case(True))
        half=close([x,u,y],[self.shape(y,x),self.shape(y,u)],halves(x,u,y))
        tmp=vs(204,3)
        half=gens(tmp,at(half,*tmp))
        def previous(li):
            old=hyp(I(d))
            step=hyp(LE(m,add(i,suc(d))))
            assoc=combine(lift(pa(3,d,O),lambda t:add(i,t)),flip(pa(2,i,O,d)))
            was=law(old,suc(i),add_lt(li,O),right(assoc,step))
            def left0(lu,lv,p4):
                first,last,form=split(p4,3)
                ex=unique(ls,top,lu,lx,first,hyp(f(s,i,x)))
                def right0(la,lb,p3):
                    g,h,shape=split(p3,3)
                    ey=unique(lt,top,la,ly,g,hyp(f(t,i,y)))
                    ee=law(was,v,lv,b,lb,last,h)
                    e=law(half,u,a,b,rw(ee,lambda z:self.shape(z,u),form),shape)
                    return combine(flip(ex),e,ey)
                return wrap_ex(inst(oldt,i,li),[a,b],right0)
            return wrap_ex(inst(olds,i,li),[u,v],left0)
        step=close0(suc(d),with_le(top,previous,final))
        agree=close([s,t,w],[ls,lt,lw,vs0,vt0],at(induction(d,I(d),start,step),m))

        li=hyp(LT(i,m))
        rx,ry=hyp(f(s,i,x)),hyp(f(s,suc(i),y))
        yes=hyp(isdigit(y,x,True))
        no=hyp(isdigit(y,x,False))
        have=intro_exists(self.bit(w,i),[(s,ls),(x,lx),(y,ly)],pack(vs0,rx,ry,yes))
        def bad(lt,lu,lv,valid,ru,rv,odd):
            both=law(agree,s,t,w,ls,lt,lw,vs0,valid)
            def same(i,li,x,lx,y,ly,rx,ry):
                bound=law(both,i,li,right(pa(3,m,i),D.in_sum(m,i)))
                tmp,alt=vs(207,2)
                fresh=intro_all([(tmp,Q),(alt,Q)],law(bound,tmp,hyp(LT(tmp,Q)),alt,hyp(LT(alt,Q))))
                return law(fresh,x,lx,y,ly,rx,ry)
            eq0=same(i,lt_trans(li,at(D.gt,m)),x,lx,u,lu,rx,ru)
            eq1=same(suc(i),add_lt(li,O),y,ly,v,lv,ry,rv)
            e=combine(flip(no),eq1,odd,lift(flip(eq0),lambda z:suc(twice(z))))
            return L(e,at(D.gt,twice(x)))
        warning=peel(hyp(self.bit(w,i)),[t,u,v],4,bad)
        neg=prove_by_contra(self.bit(w,i),warning,pa(15,suc(twice(x))))
        return close([s,w,i,x,y],[ls,lw,li,lx,ly,vs0,rx,ry],pair(intro(yes.f,have),intro(no.f,neg)))


def main():
    start('spelling')
    T=Tape(vs(80,4))
    m,Q=vs(84,2)
    result=Spelling(T,m,Q).prove()
    finish(close([*T.pars,m,Q],[*T.assumptions,LT(Q,T.b),LE(m,T.h)],result))


if __name__=='__main__':main()

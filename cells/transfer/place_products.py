"""Products of binary places, with only bounded witnesses below the top."""
from mask_digit import *


class PlaceProducts:
    def __init__(self,book):
        self.b=book
        self.addition=self.products()

    def products(self):
        b=self.b
        i,j,u,v,w,N,x,y=vs(7934,8)
        first=hyp(b.place(i,u))
        def body(k):
            return every([(v,suc(N)),(w,suc(N))],
                         chain(b.place(k,v),b.place(add(i,k),w),EQ(w,mul(u,v))))
        unit,other=given([b.place(W.Z,v),b.place(add(i,W.Z),w)])
        def large(lt):return absurd(pair(pa(6),b.unit),inst(proj(unit,1),W.O,lt),EQ(W.O,v))
        one=with_le(one_le(parts(unit,[0,0])),large,lambda e:e)
        same=first_unique(w,u,rw(pa(1,i),lambda k:b.place(k,w),other),first)
        value=combine(same,flip(pa(10,u)),lift(one,lambda k:mul(u,k)))
        columns=[(v,suc(N)),(w,suc(N))]
        start=intro_all(columns,intros([unit.f,other.f],value))
        lv,lw,now,high=given([LT(v,suc(N)),LT(w,suc(N)),b.place(suc(j),v),
                              b.place(add(i,suc(j)),w)])
        shifted=rw(b.norm(add(i,suc(j)),suc(add(i,j))),lambda k:b.place(k,w),high)
        def lower(lx,p):
            at_x,double_x=split(p)
            def upper(ly,q):
                at_y,double_y=split(q)
                prev=many(hyp(body(j)),(x,lt_trans(lx,lv)),(y,lt_trans(ly,lw)))
                eq=apply(prev,at_x,at_y)
                return combine(double_y,lift(eq,twice),flip(pa(14,u,x,x)),
                               lift(flip(double_x),lambda k:mul(u,k)))
            return get(law(b.prev,add(i,j),w,shifted),y,upper)
        step=get(law(b.prev,j,v,now),x,lower)
        advance=intro_all(columns,intros([now.f,high.f],step))
        result=induction(j,body(j),start,advance)
        v,w=vs(7954,2)
        both=at(gen(N,result),add(v,w),j)
        left0=under(D.in_sum(v,w))
        right0=under(right(b.norm(add(w,v),add(v,w)),D.in_sum(w,v)))
        return close([i,u],[first],gens([j,v,w],many(both,(v,left0),(w,right0))))

    def times(self,i,u,j,v,w,a,c,high):
        return law(self.addition,i,u,a,j,v,w,c,high)

    def locate(self,n,Q,top):
        i,p,u=vs(7942,3)
        factors=Places(self.b,Q,n,top).factors()
        target=Bex(p,suc(Q),self.b.place(i,p))
        def below(li):
            def found(lp,both):return give(target,u,lt_trans(lp,next_gt(Q)),proj(both,0))
            return get(inst(factors,i,li),u,found)
        def last(e):
            return give(target,Q,next_gt(Q),rw(flip(e),lambda z:self.b.place(z,Q),top))
        le=hyp(LE(i,n))
        return close([i],[le],with_le(le,below,last))

    def levels(self,J,Q,r,q,top,digit):
        b=self.b
        j,m,t,T,U=vs(7945,5)
        lj=hyp(LT(j,J))
        limit=mul(J,r)
        located=self.locate(limit,Q,top)
        def scale(k,z):return b.place(mul(k,r),z)
        target=some([(m,suc(J)),(t,suc(Q)),(T,suc(Q)),(U,suc(Q))],
                    conj(EQ(add(suc(j),m),J),scale(j,t),scale(suc(j),T),scale(m,U),
                         EQ(T,mul(q,t)),EQ(Q,mul(T,U))))
        def level(k,le):
            return law(located,mul(k,r),b.adj(P.scale(r,le),mul(k,r),limit))
        gap=Bex(m,suc(J),EQ(add(suc(j),m),J))
        def tail(k,eq):
            start=suc(j)
            low=right(b.norm(add(k,start),add(start,k)),D.in_sum(k,start))
            return give(gap,k,under(right(eq,low)),eq)
        left0=D.discard(j,J,lj)
        length=gap_above(left0,m,tail)
        def rest(lm,sum0):
            def current(lt,child):
                def parent(lT,large):
                    def width(lU,remaining):
                        i=mul(suc(j),r)
                        e=b.norm(add(r,mul(j,r)),i)
                        other=rw(flip(e),lambda z:b.place(z,T),large)
                        grow=self.times(r,q,mul(j,r),t,T,digit,child,other)
                        e2=trans(b.norm(add(i,mul(m,r)),mul(add(suc(j),m),r)),
                                 lift(sum0,lambda z:mul(z,r)))
                        all0=rw(flip(e2),lambda z:b.place(z,Q),top)
                        full=self.times(i,T,mul(m,r),U,Q,large,remaining,all0)
                        return put(target,[(m,lm),(t,lt),(T,lT),(U,lU)],
                                   pack(sum0,child,large,remaining,grow,full))
                    return get(level(m,D.from_succ(m,J,lm)),U,width)
                return get(level(suc(j),left0),T,parent)
            return get(level(j,weak_lt(lj)),t,current)
        return intro_all([(j,J)],get(length,m,rest))


def prove(directory,path):
    setup(path)
    W.subst_lemma=cache(W.subst_lemma)
    P.init()
    b=Book(Path(directory)/'capacity.lk')
    J,Q,r,q=vs(7950,4)
    top,digit=given([b.place(mul(J,r),Q),b.place(r,q)])
    f=PlaceProducts(b)
    result=close([J,Q,r,q],[top,digit],f.levels(J,Q,r,q,top,digit))
    finish(pair(f.addition,result))


if __name__=='__main__':prove(*sys.argv[1:])

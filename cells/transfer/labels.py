"""The finite injection estimate in a form that needs no total function.
For a hit at s, exhibit one label not used at an earlier index. Track the
number of occupied labels by induction on s, regardless of other labels.
"""
from short import *


def tagged(offset,s,x):return R(add(offset,s),x)


def used(offset,a,x):
    r=V(4600)
    return Bex(r,a,tagged(offset,r,x))


def fresh(offset,N,s):
    u=V(4601)
    return Bex(u,N,AND(tagged(offset,s,u),-used(offset,s,u)))


def new_labels(offset,N,length,hit):
    s=V(4602)
    return Ball(s,length,IF(hit(s),fresh(offset,N,s)))


def upper(N,col,indicator,small):
    """Even a prefix cut short at N has value <= N."""
    t=V(4603)
    def first(vals):return same_le(col.zero(vals[0]))
    def advance(lt,prev,old,now):
        def step(A):
            e=col.step(t,lt_le(lt,small),now[0],old[0],A)
            return left(flip(e),plus_bounds(prev,indicator.bound(t,A)))
        return indicator.pick(t,step)
    return fold(N,t,4604,lambda u:[(col,u)],lambda u,x:(x,u),first,advance)


class Labels:
    used=staticmethod(used)

    def __init__(self,C,make):
        self.C=C
        off,a=vs(4606,2)
        self.occ=make('occupied labels',[off,a],pa(15,C.below()),self.indicator(off,a))

    def indicator(self,off,a):return Indicator(self.C,lambda x:self.used(off,a,x))

    def gain(self,off,N,ln,a,extra=None):
        """Occupied prefixes grow. At a fresh label they grow strictly."""
        t=V(4610)
        A,B=self.occ(off,a),self.occ(off,suc(a))
        before,after=self.indicator(off,a),self.indicator(off,suc(a))
        if extra:r,lr,hit,unused=extra
        def prop(i,x,y):
            le=LE(x,y)
            return AND(le,IF(LT(r,i),LE(suc(x),y))) if extra else le

        def first(xs):
            x,y=xs
            first=same_le(trans(A.zero(x),flip(B.zero(y))))
            if not extra:return first
            impossible=LT(r,W.Z)
            return pair(first,intro(impossible,absurd(hyp(impossible),pa(5,r),LE(suc(x[0]),y[0]))))

        def advance(lt,prev,old,now):
            if extra:prior,strong=split(prev)
            else:prior=prev
            u,v=old
            x,y=now
            lt0=lt_le(lt,ln)
            def steps(d,e):
                f=A.step(t,lt0,x,u,d)
                g=B.step(t,lt0,y,v,e)
                on0,off0=split(d[2])
                on1,_=split(e[2])
                def yes(p):
                    k=V(4616)
                    def present(lk,tag):
                        return give(self.used(off,suc(a),t),k,lt_trans(lk,next_gt(a)),tag)
                    also=get(p,k,present)
                    return same_le(trans(use(on0,p),flip(use(on1,also))))
                monotone=decide(self.used(off,a,t),yes,
                                lambda p:left(flip(use(off0,p)),pa(5,e[0])))
                def move(le):return right(flip(g),left(flip(f),le))
                ordinary=move(plus_bounds(prior,monotone))
                if not extra:return ordinary
                condition=hyp(LT(r,suc(t)))
                def past(p):
                    return self.C.adj(plus_bounds(use(strong,p),monotone),
                                      suc(D.data(f)[1]),D.data(g)[1])
                def here(eq):
                    found=give(self.used(off,suc(a),r),a,next_gt(a),hit)
                    pos=rw(eq,lambda i:self.used(off,suc(a),i),found)
                    neg=rw(eq,lambda i:-self.used(off,a,i),unused)
                    zero,one=use(off0,neg),use(on1,pos)
                    return self.C.derive(suc(D.data(f)[1]),D.data(g)[1],prior,
                                         same_le(zero),same_le(flip(one)))
                le=with_le(D.from_succ(r,t,condition),past,here)
                better=right(flip(g),left(lift(flip(f),suc),le))
                return pair(ordinary,intro(condition.f,better))
            return before.pick(t,lambda d:after.pick(t,lambda e:steps(d,e)))

        p=induct(N,t,4611,lambda u:[(A,u),(B,u)],prop,first,advance)
        if not extra:return p
        xs=[A.given(N,V(4617)),B.given(N,V(4618))]
        return claim(xs,use(proj(take(p,*xs),1),lr))

    def cover(self,off,N,ln,length,col,indicator,labels):
        """There are at most N hits. The assumption only mentions R."""
        a=V(4620)
        def first(xs):return left(flip(col.zero(xs[0])),pa(5,xs[1][0]))
        def advance(lt,prev,old,now):
            def hit(p):
                def chosen(lr,data):
                    edge=self.gain(off,N,ln,a,(V(4626),lr,*split(data)))
                    increase=take(edge,old[1],now[1])
                    return le_le(D.add_r(prev,W.O),increase)
                return get(use(inst(labels,a,lt),p),V(4626),chosen)
            def miss(p):
                inc=take(self.gain(off,N,ln,a),old[1],now[1])
                return left(flip(pa(1,old[0][0])),le_le(prev,inc))
            def step(p):
                e=col.step(a,lt,now[0],old[0],indicator.value(a,p))
                le=hit(p) if p.f==indicator.pred(a) else miss(p)
                return left(flip(e),le)
            return decide(indicator.pred(a),step,step)
        rows=lambda u:[(col,u),(self.occ(off,u),N)]
        return fold(length,a,4621,rows,lambda i,x,y:(x,y),first,advance)

    def bound(self,off,N,ln,length,col,indicator,labels):
        proof=self.cover(off,N,ln,length,col,indicator,labels)
        x=col.given(length,V(4627))
        last=self.occ(off,length)
        end=upper(N,last,self.indicator(off,length),ln)
        def final(A):return le_le(take(proof,x,A),take(end,A))
        return claim([x],read([(last,N,V(4628))],final))


    def lower(self,off,N,ln,length,slots):
        """At least length labels below N have appeared."""
        a=V(4640)
        def first(xs):return pa(5,xs[0][0])
        def advance(lt,prev,old,now):
            r=V(4644)
            def chosen(lr,data):
                edge=self.gain(off,N,ln,a,(r,lr,*split(data)))
                return le_le(D.add_r(prev,W.O),take(edge,old[0],now[0]))
            return get(inst(slots,a,lt),r,chosen)
        rows=lambda u:[(self.occ(off,u),N)]
        return fold(length,a,4641,rows,lambda i,x:(i,x),first,advance)

    def inject(self,off,N,ln,length,slots):
        """Every source position takes a fresh label. Thus length<=N."""
        proof=self.lower(off,N,ln,length,slots)
        last=self.occ(off,length)
        end=upper(N,last,self.indicator(off,length),ln)
        return read([(last,N,V(4645))],lambda A:le_le(take(proof,A),take(end,A)))

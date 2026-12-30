"""Indexed representatives from bounded slot tests. A candidate may have
many admissible holes. Two bounded minima give a single rule for every
index at a maximum length, without an integer coding a list of holes.
"""
from minimum import least
from short import *
from threshold import test


def only_first(u,v,a,b):
    # a and b are the predicate and the absence of earlier witnesses.
    x,no=split(a)
    y,none=split(b)
    def before(p):return absurd(give(-none.f,u,p,x),none,EQ(u,v))
    def after(p):return absurd(give(-no.f,v,p,y),no,EQ(u,v))
    return tri(u,v,before,lambda e:e,after)


class Slots:
    """Subclass slot(), member() and separate() to use a cell predicate."""
    def __init__(self,K,U,N,positive):
        self.K,self.U,self.N,self.positive=K,U,N,positive
        self.limit=suc(K)

    def member(self,h):return R(mul(self.U,self.K),h)

    def mark(self,s,i,h):return R(add(mul(s,self.K),i),h)

    def slot(self,s,i,h):
        j=V(7710)
        return conj(self.member(h),self.mark(s,i,h),-Bex(j,i,self.mark(s,j,h)))

    def inside(self,hit):return proj(hit,0)

    def separate(self,s,i,j,h,first,second,li,lj):
        a,b=split(first,3)[1:]
        c,d=split(second,3)[1:]
        return only_first(i,j,pair(a,b),pair(c,d))

    def fills(self,l,s):
        i,h=vs(7686,2)
        return Ball(i,l,Bex(h,self.N,self.slot(s,i,h)))

    def reaches(self,l):
        s=V(7713)
        return Bex(s,self.U,self.fills(l,s))

    def best(self,a):
        b=V(7714)
        return AND(self.reaches(a),Ball(b,self.limit,IF(self.reaches(b),LE(b,a))))

    def earliest(self,l,s):
        v=V(7713)
        return AND(self.fills(l,s),-Bex(v,s,self.fills(l,v)))

    def eligible(self,l,i,h):
        s=V(7715)
        return Bex(s,self.U,AND(self.earliest(l,s),self.slot(s,i,h)))

    def representative(self,l,i,h):
        v=V(7716)
        return AND(self.eligible(l,i,h),-Bex(v,h,self.eligible(l,i,v)))

    def maximum(self):
        a,t,x=V(7717),V(7719),V(7720)
        b=V(7714)
        L=self.limit
        def inv(k):
            higher=Ball(b,k,chain(LT(b,L),self.reaches(b),LE(b,a)))
            return Bex(a,L,AND(self.reaches(a),higher))
        li=V(7686)
        none=absurd(hyp(LT(li,W.Z)),pa(5,li),Bex(V(7687),self.N,self.slot(W.Z,li,V(7687))))
        empty=give(self.reaches(W.Z),W.Z,self.positive,intro_all([(li,W.Z)],none))
        zero=intro_all([(b,W.Z)],intros([LT(b,L),self.reaches(b)],weak_lt(hyp(LT(b,W.Z)))))
        start=give(inv(W.Z),W.Z,under(pa(5,self.K)),pair(empty,zero))
        lb,short,hit=given([LT(b,suc(t)),LT(b,L),self.reaches(b)])
        le=D.from_succ(b,t,lb)
        def previous(lx,body):
            ok,prior=split(body)
            new=conj(LT(t,L),self.reaches(t),LT(x,t))
            def out(y,ly,p,q):
                bound=intro_all([(b,suc(t))],intros([short.f,hit.f],q))
                return give(inv(suc(t)),y,ly,pair(p,bound))
            def replace_it(w):
                lt,chosen,_=split(w,3)
                return out(t,lt,chosen,le)
            def keep(no):
                def earlier(p):return apply(inst(prior,b,p),short,hit)
                def same(e):
                    point=rw(e,self.reaches,hit)
                    enough=pack(D.L(e,short),point,hyp(LT(x,t)))
                    return left(flip(e),prove_by_contra(LT(x,t),enough,no))
                return out(x,lx,ok,with_le(le,earlier,same))
            return decide(new,replace_it,keep)
        step=get(hyp(inv(t)),x,previous)
        end=at(induction(t,inv(t),start,step),L)
        target=Bex(a,L,self.best(a))
        def final(lx,body):
            p,q=split(body)
            k=hyp(LT(b,L))
            bound=intro_all([(b,L)],use(inst(q,b,k),k))
            return give(target,x,lx,pair(p,bound))
        return get(end,x,final)

    def exists(self,a,i,li,ok):
        # The same least admissible seed works independently at every i.
        s,h,v=vs(7721,3)
        def seed(ls,full,no):
            def found(lh,point):
                choice=give(self.eligible(a,i,h),s,ls,pair(pair(full,no),point))
                return give(Bex(V(7716),self.N,self.eligible(a,i,V(7716))),h,lh,choice)
            return get(inst(full,i,li),h,found)
        available=least(ok,s,seed)
        target=Bex(h,self.N,self.representative(a,i,h))
        return least(available,v,lambda lv,p,q:give(target,v,lv,pair(p,q)))

    def subset(self,a,i,h,rep):
        return get(proj(rep,0),V(7724),lambda _,p:self.inside(proj(p,1)))

    def disjoint(self,a,i,j,h,li,lj,one,two):
        s,v=vs(7724,2)
        def left0(ls,part):
            early,hit=split(part)
            def right0(lv,data):
                other,there=split(data)
                eq=only_first(s,v,early,other)
                moved=rw(eq,lambda u:self.slot(u,i,h),hit)
                return self.separate(v,i,j,h,moved,there,li,lj)
            return get(proj(two,0),v,right0)
        return get(proj(one,0),s,left0)

    def laws(self):
        a,b,i,j,h,k=vs(7726,6)
        la,lb,li,lj=given([LT(a,self.limit),LT(b,self.limit),LT(i,a),LT(j,a)])
        same,also=given([self.best(a),self.best(b)])
        ok,big=split(same)
        other,top=split(also)
        eq=D.anti(use(inst(top,a,la),ok),use(inst(big,b,lb),other))
        unique=intro_all([(b,self.limit)],intro(also.f,eq))
        hit,second,next0=given([self.representative(a,i,h),self.representative(a,i,k),
                               self.representative(a,j,h)])
        total=self.exists(a,i,li,ok)
        member=self.subset(a,i,h,hit)
        functional=intro_all([(k,self.N)],intro(second.f,only_first(h,k,hit,second)))
        separate=self.disjoint(a,i,j,h,li,lj,hit,next0)
        diff=intro_all([(j,a)],intro(next0.f,separate))
        rule=intro_all([(h,self.N)],intro(hit.f,pack(member,functional,diff)))
        choices=intro_all([(i,a)],pair(total,rule))
        return intro_all([(a,self.limit)],intro(same.f,pair(unique,choices)))

    def passes(self,d):
        r,l,s=vs(7683,3)
        return some([(r,self.K),(l,self.limit),(s,self.U)],
                    conj(LE(sq(r),d),LE(self.K,add(l,r)),self.fills(l,s)))

    def digits(self):
        a,d,r,l,s=vs(7735,5)
        top=hyp(self.best(a))
        ok,upper=split(top)
        hit,threshold=self.passes(d),test(self.K,a,d)
        def forward(lr,ll,ls,data):
            low,size,slots=split(data,3)
            enough=give(self.reaches(l),s,ls,slots)
            less=use(inst(upper,l,ll),enough)
            return give(threshold,r,lr,pair(low,le_le(size,D.add_r(less,r))))
        def backward(lr,p):
            def fill(ls,slots):
                return put(hit,[(r,lr),(a,hyp(LT(a,self.limit))),(s,ls)],pack(*split(p),slots))
            return get(ok,s,fill)
        yes=intro(hit,wrap_ex(hyp(hit),[r,l,s],forward))
        no=intro(threshold,get(hyp(threshold),r,backward))
        return intro_all([(a,self.limit)],intro(top.f,gen(d,pair(yes,no))))

    def theorem(self):return pack(self.maximum(),self.laws(),self.digits())


def prove(directory,path):
    setup(path)
    W.subst_lemma=cache(W.subst_lemma)
    P.init()
    K,U,N=vs(7740,3)
    pos=hyp(LT(W.Z,U))
    slots=Slots(K,U,N,pos)
    finish(close([K,U,N],[pos],slots.theorem()))


if __name__=='__main__':prove(*sys.argv[1:])

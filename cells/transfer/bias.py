"""Step down the paired partial seed lists. No sums or averages are
taken for granted, and the two children may switch order at each index.
"""
from drift import *


def address_pair(f,g,h,k):
    return OR(AND(IF(f,h),IF(g,k)),AND(IF(f,k),IF(g,h)))


def ordered(f,g,fn):
    """Provide indicators d,e for f,g and d<=e under f -> g."""
    pred,p,q=fn
    def yes(hit):
        return pred(p(hit),q(use(f,hit)),pa(15,W.O))
    def no(miss):
        def step(v):
            A=q(v)
            return pred(p(miss),A,pa(5,A[0]))
        return decide(g,step,step)
    return decide(-W.expr[f.f][1],yes,no)


def compare_rows(C,n,left0,right0,point):
    (L,p),(R0,q)=left0,right0
    def local(t,lt,done):
        return ordered(inst(point,t,lt),q.pred(t),
                       (lambda a,b,le:done([a,b],le),lambda h:p.value(t,h),lambda h:q.value(t,h)))
    return linear(C,n,[L,R0],lambda x,y:(x,y),local)


class Paired:
    def init_pairs(self):
        C=self.C
        self.T0,self.err,self.mark,self.long_mark=vs(6000,4)
        self.D=C.below()
        self.lp=D.factor(C.high[2],self.P)
        self.price0=hyp(LE(add(four0(mul(self.T0,self.err)),twice(self.err)),self.E))
        k=V(6004)
        self.plain=self.build('challenge tests',[k],pa(15,self.D),self.observed(k))
        self.raw_laws=self.laws[-1]

    def short(self,k):return Initial(self.plain(k),self.lp)
    def brief(self,k):return self.short(k),self.observed(k)
    def seen(self,i,g):return R(add(self.mark,i),g)
    def long(self,k):return R(self.long_mark,k)

    def structure(self):
        i,g,r,s,u=vs(6010,5)
        Z,X,P=W.Z,self.C.codes,self.P
        low=Ball(g,X,IF(self.seen(Z,g),Ball(u,P,IF(probe(self.C,g,u),probe(self.C,suc(g),u)))))
        def pol(a,b,c,d):
            return Ball(u,P,address_pair(probe(self.C,a,u),probe(self.C,b,u),probe(self.C,c,u),probe(self.C,d,u)))
        v=twice(W.O)
        plus=pol(g,add(g,v),r,s)
        minus=pol(suc(r),suc(s),suc(g),add(suc(g),v))
        frame=some([(r,X),(s,X)],conj(self.seen(i,r),self.seen(i,s),plus,minus))
        more=Ball(i,self.T0,Ball(g,X,IF(self.seen(suc(i),g),frame)))
        return given([low,more])

    def align(self,a,b,c,d,point):
        names=[a,b,c,d]
        def local(t,lt,done):
            F,G,H,K=[self.observed(n) for n in names]
            fact0=inst(point,t,lt)
            left1,right1=W.expr[fact0.f][1:]
            def side(case,reverse):
                p,q=split(case)
                L,M=(K,H) if reverse else (H,K)
                def put0(X,Y,le):
                    def put1(U,V0,bound):
                        Z0,Z1=(V0,Y) if reverse else (Y,V0)
                        cmp=self.C.adj(plus_bounds(le,bound),add(X[0],U[0]),add(Z0[0],Z1[0]))
                        return done([X,U,Z0,Z1],cmp)
                    return ordered(q,M.pred(t),(put1,lambda h:G.value(t,h),lambda h:M.value(t,h)))
                return ordered(p,L.pred(t),(put0,lambda h:F.value(t,h),lambda h:L.value(t,h)))
            return cases(fact0,side(hyp(left1),False),side(hyp(right1),True))
        return linear(self.C,self.P,[self.short(n) for n in names],
                      lambda w,x,y,z:(add(w,x),add(y,z)),local)

    def excess(self,a,b,n,budget):
        x,y=vs(6020,2)
        return some([(x,self.C.B),(y,self.C.B)],
                    conj(self.plain(a).graph(n,x),self.plain(b).graph(n,y),LT(add(y,budget),x)))

    def short_failure(self):
        i,g=vs(6022,2)
        def fail(k):return self.excess(k,add(k,twice(W.O)),self.P,twice(self.err))
        # At the other member of the pair the complement has the gain.
        fail2=self.excess(add(suc(g),twice(W.O)),suc(g),self.P,twice(self.err))
        return some([(i,self.T0),(g,self.C.codes)],AND(self.seen(suc(i),g),OR(fail(g),fail2)))

    def long_failure(self):
        k=V(6024)
        bias=twice(mul(self.p,self.err))
        return Bex(k,self.C.codes,AND(self.long(k),self.excess(k,add(k,self.P),self.D,bias)))

    def exhibit(self,a,b,n,budget,X,Y,bad):
        x,bx,gx=X
        y,by,gy=Y
        return put(self.excess(a,b,n,budget),[(x,bx),(y,by)],pack(gx,gy,bad))

    def no_short(self,no,i,li,g,lg,tag,X,Y,second):
        v=twice(W.O)
        cost=twice(self.err)
        left0=(g,add(g,v))
        right0=(add(suc(g),v),suc(g))
        a,b=right0 if second else left0
        c,d=left0 if second else right0
        bad=hyp(LT(add(Y[0],cost),X[0]))
        first=self.exhibit(a,b,self.P,cost,X,Y,bad)
        proof=ors(first,self.excess(c,d,self.P,cost),not second)
        out=put(-no.f,[(i,li),(g,lg)],pair(tag,proof))
        return prove_by_contra(bad.f,out,no)

    def invariant(self,i,g,x,y):
        return LE(x,add(y,twice(mul(i,self.err))))

    def compare_pairs(self,low,more,no):
        C,T,X,n=self.C,self.T0,self.C.codes,self.P
        i,g,x,y=vs(6030,4)
        lg=hyp(LT(g,X))
        A,B=self.plain(g).given(n,x),self.plain(suc(g)).given(n,y)
        formula=IF(LE(i,T),Ball(g,X,IF(self.seen(i,g),schema([A,B],self.invariant(i,g,x,y)))))
        def finish0(k,pr):
            return intro(LE(k,T),intro_all([(g,X)],intro(self.seen(k,g),claim([A,B],pr))))
        both=use(inst(low,g,lg),hyp(self.seen(W.Z,g)))
        root=compare_rows(C,n,self.brief(g),self.brief(suc(g)),both)
        base=finish0(W.Z,C.adj(take(root,A,B),x,add(y,twice(mul(W.Z,self.err)))))
        gate=hyp(LE(suc(i),T))
        li=lt_le(next_gt(i),gate)
        earlier=use(hyp(formula),weak_lt(li))
        tag=hyp(self.seen(suc(i),g))
        children=use(many(more,(i,li),(g,lg)),tag)
        r,s=vs(6034,2)
        v=twice(W.O)
        a,b=add(g,v),add(suc(g),v)
        def pair0(lr,ls,body):
            ur,us,up0,down0=split(body,4)
            match0=self.align(g,a,r,s,up0)
            match1=self.align(suc(r),suc(s),suc(g),b,down0)
            def got(U,V0,D0,D1,F0,F1):
                e0=self.no_short(no,i,li,g,lg,tag,A,U,False)
                e1=self.no_short(no,i,li,g,lg,tag,V0,B,True)
                le0=take(use(inst(earlier,r,lr),ur),D0,D1)
                le1=take(use(inst(earlier,s,ls),us),F0,F1)
                sum0=take(match0,A,U,D0,F0)
                sum1=take(match1,D1,F1,B,V0)
                lhs,rhs=x,add(y,twice(mul(suc(i),self.err)))
                bound=C.derive(mul(v,lhs),mul(v,rhs),e0,e1,le0,le1,sum0,sum1)
                return cancel_times(twice_pos(pa(6)),bound)
            names=[a,b,r,suc(r),s,suc(s)]
            return read([(self.plain(k),n,z) for k,z in zip(names,vs(6036,6))],got)
        step=finish0(suc(i),wrap_ex(children,[r,s],pair0))
        result=induction(i,formula,base,step)
        stats('paired seed induction')
        return use(at(result,T),pa(15,T))


class PairTest(Paired):
    """The short-choice estimate may also be checked in isolation."""
    def __init__(self,C):
        self.C=C
        self.p=sq(sq(C.H))
        self.P=sq(self.p)
        self.E=V(6044)
        self.laws=[]
        self.init_pairs()

    def observed(self,k):return Indicator(self.C,lambda i:probe(self.C,k,i))
    def build(self,*args):
        p=self.C.sum(*args)
        self.laws.append(p)
        return self.C.family(p)


def prove(C):
    t=PairTest(C)
    low,more=t.structure()
    no=hyp(-t.short_failure())
    out=t.compare_pairs(low,more,no)
    return close([t.T0,t.err,t.mark],[],pair(t.raw_laws,close([],[low,more,no],out)))


if __name__=='__main__':export(prove,*sys.argv[1:])

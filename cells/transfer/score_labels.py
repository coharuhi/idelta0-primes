"""One label x*p+r for each charged agreement of two predictions."""
from multiplier import *
from seed_action import known_left
from triple import split_digit
from long_tests import within


class ScoreLabels(Multiplier):
    def __init__(self,*args):
        super().__init__(*args)
        self.P=sq(self.p)
        self.pP=product(self.pp,self.pp)

    def index(self,x,u):return add(mul(x,self.p),u)
    def address(self,x,u,post):
        t=self.index(x,u)
        return add(self.P,t) if post else t

    def inside(self,x,lx,u,lu):
        return L(lift(pa(12,self.p,x),lambda t:add(t,u)),within(self.pp,lx,lu))

    def unpack_pair(self,x,u,X,U,lu,lU,eq):
        def normal(x,u):return lift(pa(12,x,self.p),lambda z:add(z,u))
        fixed=combine(flip(normal(x,u)),eq,normal(X,U))
        return split_digit(self.pp,x,X,u,U,lu,lU,fixed)

    def divide(self,t,lt,x,u,fn):
        def got(_,lu,eq):
            low,_=D.under(self.p,t,self.pp,x,u,lu,eq)
            big=hyp(LE(self.p,x))
            lx=prove_by_contra(big.f,lt,le_le(D.times_l(self.pp,big),low))
            exact=trans(eq,lift(pa(12,self.p,x),lambda s:add(s,u)))
            return fn(lx,lu,exact)
        return wrap_ex(at(use(at(D.div,self.p),self.pp),t),[x,u],got)

    def at_value(self,v,x,a):return self.evaluate(self.entry(v),x,a)

    def prediction(self,v,t):
        x,u,a=vs(3150,3)
        here=OR(*(EQ(t,self.address(x,u,post)) for post in (False,True)))
        data=conj(here,self.at_value(v,x,a),self.scalar(a,u))
        return some([(s,self.p) for s in (x,u,a)],data)

    def score(self,ask,v,t):return iff(ask(t),self.prediction(v,t))

    def mark(self,v,w,t,z):
        x,u,r,a,b=vs(3153,5)
        def way(post):return AND(EQ(t,self.address(x,u,post)),self.token(a,b,u,r,post))
        data=conj(EQ(z,self.index(x,r)),self.at_value(v,x,a),self.at_value(w,x,b),
                  OR(way(False),way(True)))
        return some([(s,self.p) for s in (x,u,r,a,b)],data)

    def used(self,v,w,n,z):
        s=V(3158)
        return Bex(s,n,self.mark(v,w,s,z))

    def fresh(self,v,w,t):
        z=V(3159)
        return Bex(z,self.P,AND(self.mark(v,w,t,z),-self.used(v,w,t,z)))

    def prediction_at(self,v,x,lx,u,lu,post,a,la,value):
        t=self.address(x,u,post)
        read=self.prediction(v,t)
        X,U,A=vs(3160,3)
        def got(lX,lU,lA,data):
            loc,other,signal=split(data,3)
            def same(side):
                e=hyp(EQ(t,self.address(X,U,side)))
                if side!=post:
                    if post:
                        wrong=L(flip(e),self.inside(X,lX,U,lU))
                        large=D.in_sum(self.P,self.index(x,u))
                    else:
                        wrong=L(e,self.inside(x,lx,u,lu))
                        large=D.in_sum(self.P,self.index(X,U))
                    return absurd(wrong,large,self.scalar(a,u))
                eq=cancel_left(e,self.index(x,u),self.index(X,U)) if post else e
                ex,eu=self.unpack_pair(x,u,X,U,lu,lU,eq)
                at_x=rw(flip(ex),lambda y:self.at_value(v,y,A),other)
                ea=self.unique(self.entry(v),x,lx,A,lA,a,la,at_x,value)
                return rw(flip(eu),lambda z:self.scalar(a,z),rw(ea,lambda y:self.scalar(y,U),signal))
            return cases(loc,same(False),same(True))
        forward=wrap_ex(hyp(read),[X,U,A],got)
        loc=ors(refl(t),EQ(t,self.address(x,u,not post)),not post)
        scalar=self.scalar(a,u)
        back=put(read,[(x,lx),(u,lu),(a,la)],pack(loc,value,hyp(scalar)))
        return pair(intro(read,forward),intro(scalar,back))

    def previous(self,v,w,x,lx,u,lu,post,a,la,b,lb,A,B,r,lr,tag):
        t=self.address(x,u,post)
        z=self.index(x,r)
        n,X,U,R0,A0,B0=vs(3163,6)
        old=self.used(v,w,t,z)
        def earlier(ln,other):
            def got(lX,lU,lR,lA,lB,data):
                eq,av,bv,ways=split(data,4)
                ex,er=self.unpack_pair(x,r,X,R0,lr,lR,eq)
                def point(c,d,lc,ld,k,actual,read):
                    moved=rw(flip(ex),lambda y:self.at_value(k,y,d),read)
                    return self.unique(self.entry(k),x,lx,d,ld,c,lc,moved,actual)
                ea=point(a,A0,la,lA,v,A,av)
                eb=point(b,B0,lb,lB,w,B,bv)
                def side(s):
                    loc=hyp(AND(EQ(n,self.address(X,U,s)),self.token(A0,B0,U,R0,s)))
                    at_n,assigned=split(loc)
                    first=rw(ea,lambda q:self.token(q,B0,U,R0,s),assigned)
                    second=rw(eb,lambda q:self.token(a,q,U,R0,s),first)
                    label=rw(flip(er),lambda q:self.token(a,b,U,q,s),second)
                    if s!=post:
                        if post:return self.incompatible(a,b,U,u,r,label,tag)
                        return self.incompatible(a,b,u,U,r,tag,label)
                    eu=self.untag(a,la,b,lb,r,U,lU,u,lu,s,label,tag)
                    end=combine(at_n,lift(flip(ex),lambda y:self.address(y,U,s)),
                                lift(eu,lambda y:self.address(x,y,s)))
                    clash=L(end,ln)
                    return absurd(clash,pa(15,t),LT(W.Z,W.Z))
                return cases(ways,side(False),side(True))
            return wrap_ex(other,[X,U,R0,A0,B0],got)
        return prove_by_contra(old,get(hyp(old),n,earlier),pa(15,W.Z))

    def issue(self,v,w,x,lx,u,lu,post,a,la,b,lb,A,B,match,diff):
        t=self.address(x,u,post)
        r=V(3169)
        def got(lr,tag):
            z=self.index(x,r)
            where=pair(refl(t),tag)
            other=AND(EQ(t,self.address(x,u,not post)),self.token(a,b,u,r,not post))
            body=pack(refl(z),A,B,ors(where,other,not post))
            mark=put(self.mark(v,w,t,z),[(x,lx),(u,lu),(r,lr),(a,la),(b,lb)],body)
            unused=self.previous(v,w,x,lx,u,lu,post,a,la,b,lb,A,B,r,lr,tag)
            return give(self.fresh(v,w,t),z,self.inside(x,lx,r,lr),pair(mark,unused))
        return get(self.choose_token(a,b,u,lu,post,match,diff),r,got)

    def at_point(self,ask,v,w,x,lx,u,lu,post,agree,no=None):
        a,b=vs(3170,2)
        t=self.address(x,u,post)
        def got(la,A):
            def more(lb,B):
                f=ask(t)
                def branch(truth):
                    one=known_left(f,self.prediction(v,t),truth)
                    two=known_left(f,self.prediction(w,t),truth)
                    both=together(together(reverse(one),agree),two)
                    return both if truth.f==f else negated(both)
                matched=decide(f,branch,branch)
                av=self.prediction_at(v,x,lx,u,lu,post,a,la,A)
                bv=self.prediction_at(w,x,lx,u,lu,post,b,lb,B)
                low=together(together(reverse(av),matched),bv)
                diff=None
                if post:
                    eq=hyp(EQ(a,b))
                    same=rw(flip(eq),lambda y:self.at_value(w,x,y),B)
                    diff=prove_by_contra(eq.f,pair(A,same),inst(no,a,la))
                return self.issue(v,w,x,lx,u,lu,post,a,la,b,lb,A,B,low,diff)
            return get(self.total(self.entry(w),x,lx),b,more)
        return get(self.total(self.entry(v),x,lx),a,got)

    def charge(self,ask,v,w,t):
        match=iff(self.score(ask,v,t),self.score(ask,w,t))
        return IF(match,self.fresh(v,w,t))

    def charges(self,ask,v,w):
        t,x,u,a=vs(3172,4)
        lt,lx,lu=given([LT(t,self.P),LT(x,self.p),LT(u,self.p)])
        def first(bx,bu,eq):
            pos=self.index(x,u)
            both=hyp(-W.expr[self.charge(ask,v,w,pos)][1])
            paid=self.at_point(ask,v,w,x,bx,u,bu,False,both)
            return rw(flip(eq),lambda s:self.charge(ask,v,w,s),intro(both.f,paid))
        one=intro_all([(t,self.P)],self.divide(t,lt,x,u,first))
        no=hyp(Ball(a,self.p,-AND(self.at_value(v,x,a),self.at_value(w,x,a))))
        addr=self.address(x,u,True)
        agree=hyp(-W.expr[self.charge(ask,v,w,addr)][1])
        paid=self.at_point(ask,v,w,x,lx,u,lu,True,agree,no)
        two=intro_all([(x,self.p)],intro(no.f,intro_all([(u,self.p)],intro(agree.f,paid))))
        return pair(one,two)


def prove(directory,path):
    setup(path)
    W.subst_lemma=cache(W.subst_lemma)
    P.init()
    b=Book(Path(directory)/'capacity.lk')
    args=vs(3053,5)
    vec=ScoreLabels(b,Radix(b,0),*args)
    v,w=vs(3176,2)
    result=vec.charges(lambda t:R(t,W.Z),v,w)
    finish(close([*args,v,w],[*vec.inputs(),vec.ops.field,vec.ops.xor],result))


if __name__=='__main__':prove(*sys.argv[1:])

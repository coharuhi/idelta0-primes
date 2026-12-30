"""Convert test advantage to accuracy on one or several slices.
A certified slice has both a good target and an isolating evaluation.
"""
from freed import *
from isolate import Isolate
from copy import copy


def obtain(ind,t,v,fn):
    goal=Bex(v,ind.C.B,ind.graph(t,v))
    exists=ind.pick(t,lambda A:give(goal,*A))
    return get(exists,v,lambda lt,g:fn((v,lt,g)))


def positive(p,A,B):
    a,_,x=A
    b,_,y=B
    ax,an=split(x)
    by,_=split(y)
    def yes(f):return same_le(trans(use(ax,f),flip(use(by,use(p,f)))))
    def no(f):return left(flip(use(an,f)),pa(5,b))
    return decide(-W.expr[p.f][1],yes,no)


def complementary(p,A,B):
    """If the first bit is false the second is true."""
    a,_,x=A
    b,_,y=B
    ax,_=split(x)
    by,_=split(y)
    def yes(f):return left(use(ax,f),D.in_sum(a,b))
    def no(f):
        le=right(pa(3,b,a),D.in_sum(b,a))
        return left(use(by,use(p,f)),le)
    return decide(W.expr[p.f][1],yes,no)


def reference_bit(reader,o,t):
    if hasattr(reader,'reference_hit'):return reader.reference_hit(o,t)
    return R(add(o,t),W.Z)


class Advice:
    isolation_class=Isolate

    def prepare_advice(self):
        C=self.C
        self.start0,self.stride,self.r=vs(6300,3)
        self.slices_room=hyp(LE(mul(self.p,self.r),self.err))
        # The selected correctness matrix uses its own interpretation of R.
        # It shares the same tape parameters and arithmetic proofs.
        I=self.isolation=self.isolation_class(copy(C))
        self.raw_family=gen(I.o,I.present)
        self.read_score=self.score_reader(I)
        self.max_degree=I.d
        self.gap=hyp(LT(twice(prod(self.p,self.P,I.d)),sq(self.err)))
        self.n=twice(self.P)
        witness=close([I.bias],[I.gap],gen(I.o,I.isolate()))
        self.iso=use(at(witness,self.err),self.gap)
        self.claim_tables=[p.f for p in I.requirements()]
        self.keys=W.sub(I.isolated(),I.bias,self.err)
        stats('isolating evaluation')
        k=V(6303)
        self.howmany=self.build('certified slices',[k],
                                le_le(D.factor(C.high[2],self.p),D.factor(C.high[2],self.P)),
                                self.certificate_bit(k),1)
        self.certified_laws=self.laws[-1]

    def score_reader(self,I):return self.C.family(self.raw_family)

    def extra(self):
        I=self.isolation
        return [I.two,I.small,self.gap,self.slices_room]

    def fields(self):return [self.max_degree,self.start0,self.stride,self.r]

    def short_offset(self,i,g,second):
        loc=twice(add(mul(i,self.C.codes),g))
        return add(self.start0,mul(self.stride,suc(loc) if second else loc))

    def long_offset(self,k,y):
        loc=add(twice(mul(self.T0,self.C.codes)),add(mul(k,self.p),y))
        return add(self.start0,mul(self.stride,loc))

    def qualified(self,o):
        x=V(6304)
        return Bex(x,self.C.B,AND(self.read_score(o,W.Z).graph(self.n,x),LE(add(self.P,self.err),x)))

    def certified(self,o):
        return AND(self.qualified(o),W.sub(self.keys,self.isolation.o,o))

    def certificate_bit(self,k):
        return Indicator(self.C,lambda y:self.certified(self.long_offset(k,y)))

    def predictions(self,l,r,start,o):
        t=V(6305)
        def pred(u):return reference_bit(self,o,u)
        return Ball(t,self.P,address_pair(probe(self.C,l,add(start,t)),-probe(self.C,r,add(start,t)),pred(t),pred(add(self.P,t))))

    def ledger(self,l,r,start,o):
        return conj(*[W.sub(f,self.isolation.o,o) for f in self.claim_tables],
                    self.predictions(l,r,start,o))

    def table_conditions(self):
        i,g,k,y=vs(6306,4)
        v=twice(W.O)
        pre=self.ledger(g,add(g,v),W.Z,self.short_offset(i,g,False))
        post=self.ledger(add(suc(g),v),suc(g),W.Z,self.short_offset(i,g,True))
        short=every([(i,self.T0),(g,self.C.codes)],IF(self.seen(suc(i),g),AND(pre,post)))
        one=self.ledger(k,add(k,self.P),mul(y,self.P),self.long_offset(k,y))
        long=Ball(k,self.C.codes,IF(self.long(k),Ball(y,self.p,one)))
        return given([short,long])

    def collapse(self,comparison,X,Y,A,B):
        """For each input, the number correct dominates 1+old-new."""
        def fwd(p,swap):
            f,g=split(p)
            a,b=(B,A) if swap else (A,B)
            p0=positive(f,X,a)
            p1=complementary(g,Y,b)
            return self.C.adj(plus_bounds(p0,p1),suc(X[0]),add(Y[0],add(A[0],B[0])))
        _,a,b=W.expr[comparison.f]
        return cases(comparison,fwd(hyp(a),False),fwd(hyp(b),True))

    def improvement(self,l,r,start,o,ls,point,A,B,X,Y,T):
        """For the block [start,start+P), if Q is the number correct,
        then P + the difference in hits is at most Q.
        """
        C,n=self.C,self.P
        f,g=self.plain(l),self.plain(r)
        score=self.read_score(o,W.Z)
        t=V(6310)
        raw_bit=Indicator(C,lambda u:reference_bit(self,o,u))
        def with_mid(M):
            def terms(j,x,y,a,b):
                return add(add(x,j),add(B[0],M[0])),add(add(y,A[0]),add(a,b))
            def first(xs):
                Q,V0,U,F=xs
                e=f.same(start,move_index(f,pa(1,start),Q),A)
                h=g.same(start,move_index(g,pa(1,start),V0),B)
                z=score.zero(U)
                v=score.same(n,move_index(score,pa(1,n),F),M)
                return C.derive(*terms(W.Z,*[a[0] for a in xs]),same_le(e),same_le(flip(h)),
                                same_le(flip(z)),same_le(flip(v)))
            def advance(lt,prev,old,now):
                args=[(f,self.observed(l),add(start,t),lt_le(D.add_l(start,lt),ls)),
                      (g,self.observed(r),add(start,t),lt_le(D.add_l(start,lt),ls)),
                      (score,raw_bit,t,lt_le(lt,D.in_sum(n,n))),
                      (score,raw_bit,add(n,t),D.add_l(n,lt))]
                point0=inst(point,t,lt)
                def choose(i,selected):
                    if i<len(args):
                        col,ind,index,_=args[i]
                        return obtain(ind,index,V(6320+i),lambda U:choose(i+1,selected+[U]))
                    gain=self.collapse(point0,*selected)
                    eqs=[]
                    for m,(col,_,index,below) in enumerate(args):
                        index0=[add(start,suc(t)),add(start,suc(t)),suc(t),add(n,suc(t))][m]
                        hit=move_index(col,C.norm(index0,suc(index)),now[m])
                        e=col.step(index,below,hit,old[m],selected[m])
                        eqs.append(same_le(e if m==0 else flip(e)))
                    return C.derive(*terms(suc(t),*[x[0] for x in now]),prev,gain,*eqs)
                return choose(0,[])
            def cols(j):
                return [(f,add(start,j)),(g,add(start,j)),(score,j),(score,add(n,j))]
            bound=take(fold(n,t,6311,cols,terms,first,advance),X,Y,M,T)
            return C.derive(add(add(X[0],n),B[0]),add(add(Y[0],A[0]),T[0]),bound)
        return read([(score,n,V(6324))],with_mid)

    def gain_lemma(self):
        l,r,start,o,a,b,x,y,t=vs(6325,9)
        ls=hyp(LE(add(start,self.P),self.D))
        pred=hyp(self.predictions(l,r,start,o))
        A=self.plain(l).given(start,a)
        B=self.plain(r).given(start,b)
        X=self.plain(l).given(add(start,self.P),x)
        Y=self.plain(r).given(add(start,self.P),y)
        T=self.read_score(o,W.Z).given(self.n,t)
        p=self.improvement(l,r,start,o,ls,pred,A,B,X,Y,T)
        stats('prediction scores')
        return close([l,r,start,o],[ls,pred],claim([A,B,X,Y,T],p))

    def certify(self,o,T,large,root,pairs):
        b=V(6304)
        threshold=Bex(b,self.C.B,AND(self.read_score(o,W.Z).graph(self.n,b),LE(add(self.P,self.err),b)))
        score=give(threshold,T[0],T[1],pair(T[2],large))
        point=apply(at(self.iso,o),root,pairs)
        return check(self.certified(o),pair(score,point))


    def short_result(self,gain,l,r,o,table,excess):
        C,n=self.C,self.P
        f,g=self.plain(l),self.plain(r)
        root,pairs,point=split(table,3)
        setup0=apply(at(gain,l,r,W.Z,o),left(flip(eq0(n)),self.lp),point)
        x,y,a,b,z=vs(6334,5)
        def open0(bx,by,data):
            gx,gy,bad=split(data,3)
            X=move_index(f,flip(eq0(n)),(x,bx,gx))
            Y=move_index(g,flip(eq0(n)),(y,by,gy))
            def got(A,B,T):
                le=take(setup0,A,B,X,Y,T)
                large=C.derive(add(n,self.err),z,le,same_le(f.zero(A)),same_le(flip(g.zero(B))),
                               weak_lt(bad),pa(5,self.err))
                return self.certify(o,T,large,root,pairs)
            return read([(f,W.Z,a),(g,W.Z,b),(self.read_score(o,W.Z),self.n,z)],got)
        return wrap_ex(excess,[x,y],open0)

    def long_result(self,gain,k,ledgers,excess,source=None):
        C,n,p=self.C,self.P,self.p
        l=k if source is None else source
        r=add(l,n)
        f,g=self.plain(l),self.plain(r)
        count=self.howmany(k)
        i=V(6340)
        def terms(u,x,y,t):
            return x,add(add(y,mul(u,self.err)),mul(n,t))
        def first(xs):
            X,Y,T=xs
            x0=f.zero(move_index(f,mul0(n),X))
            return C.derive(*terms(W.Z,X[0],Y[0],T[0]),same_le(x0),pa(5,Y[0]),pa(5,mul(n,T[0])))
        def advance(li,prev,old,now):
            start=mul(i,n)
            o=self.long_offset(k,i)
            root,pairs,point=split(inst(ledgers,i,li),3)
            ls=C.adj(P.scale(n,D.discard(i,p,li)),add(start,n),self.D)
            e=C.norm(mul(suc(i),n),add(start,n))
            X,Y,T=now
            step=apply(at(gain,l,r,start,o),ls,point)
            def got(U):
                le=take(step,old[0],old[1],move_index(f,e,X),move_index(g,e,Y),U)
                def hit(q):
                    inc=self.certificate_bit(k).value(i,q)
                    eq=count.step(i,li,T,old[2],inc)
                    if q.f==self.certified(o):
                        top=right(pa(10,self.n),self.read_score(o,W.Z).bound_at(self.n,U))
                        bound=C.derive(U[0],add(add(n,self.err),mul(n,inc[0])),top,pa(5,self.err))
                    else:
                        ge=hyp(LE(add(n,self.err),U[0]))
                        witness=self.certify(o,U,ge,root,pairs)
                        small=prove_by_contra(ge.f,witness,q)
                        bound=C.adj(weak_lt(small),U[0],add(add(n,self.err),mul(n,inc[0])))
                    return C.derive(*terms(suc(i),X[0],Y[0],T[0]),prev,le,bound,P.scale(n,same_le(flip(eq))))
                return decide(self.certified(o),hit,hit)
            return read([(self.read_score(o,W.Z),self.n,V(6348))],got)
        cols=lambda u:[(f,mul(u,n)),(g,mul(u,n)),(count,u)]
        total=fold(p,i,6341,cols,terms,first,advance)
        x,y,z=vs(6350,3)
        def open0(bx,by,data):
            gx,gy,bad=split(data,3)
            e=C.norm(self.D,mul(p,n))
            X,Y=move_index(f,e,(x,bx,gx)),move_index(g,e,(y,by,gy))
            def bound(T):
                final=take(total,X,Y,T)
                small=hyp(LE(z,self.r))
                compare=C.derive(x,add(y,twice(mul(p,self.err))),final,
                                 P.scale(n,small),P.scale(p,self.slices_room))
                return prove_by_contra(small.f,compare,bad)
            return read([(count,p,z)],lambda T:give(self.many_slices(k),z,T[1],pair(T[2],bound(T))))
        result=wrap_ex(excess,[x,y],open0)
        stats('many certified slices')
        return result

    def many_slices(self,k):
        z=V(6352)
        return Bex(z,self.C.B,AND(self.howmany(k).graph(self.p,z),LT(self.r,z)))

    def outcomes(self):
        i,g,k=vs(6353,3)
        one=self.certified(self.short_offset(i,g,False))
        two=self.certified(self.short_offset(i,g,True))
        short=some([(i,self.T0),(g,self.C.codes)],AND(self.seen(suc(i),g),OR(one,two)))
        long=Bex(k,self.C.codes,AND(self.long(k),self.many_slices(k)))
        return short,long

    def promote(self,failure,short_tables,long_tables):
        gain=self.gain_lemma()
        short,long=self.outcomes()
        i,g,k=vs(6356,3)
        def one(li,lg,data):
            mark,which=split(data)
            pre,post=split(use(many(short_tables,(i,li),(g,lg)),mark))
            v=twice(W.O)
            a,b=W.expr[which.f][1:]
            left0=self.short_result(gain,g,add(g,v),self.short_offset(i,g,False),pre,hyp(a))
            right0=self.short_result(gain,add(suc(g),v),suc(g),self.short_offset(i,g,True),post,hyp(b))
            win=cases(which,ors(left0,right0.f),ors(right0,left0.f,False))
            return ors(put(short,[(i,li),(g,lg)],pair(mark,win)),long)
        def many0(lk,data):
            tag,bad=split(data)
            ledger=use(inst(long_tables,k,lk),tag)
            yes=self.long_result(gain,k,ledger,bad)
            return ors(give(long,k,lk,pair(tag,yes)),short,False)
        return cases(failure,wrap_ex(hyp(self.short_failure()),[i,g],one),
                     get(hyp(self.long_failure()),k,many0))


class Localization(Advice,PairTest):
    def __init__(self,C):
        PairTest.__init__(self,C)
        self.prepare_advice()


def prove(C):
    t=Localization(C)
    bad=hyp(OR(t.short_failure(),t.long_failure()))
    short,long=t.table_conditions()
    proof=t.promote(bad,short,long)
    params=[t.T0,t.err,t.mark,t.long_mark,*t.fields()]
    statement=pack(t.raw_laws,t.raw_family,t.certified_laws,close([],[short,long,bad],proof))
    return close(params,t.extra(),statement)


if __name__=='__main__':export(prove,*sys.argv[1:])

"""Two dyadic interval comparisons. First align the hits with the two
score columns inside a slice. Then align whole slices with certificates.
Neither proof needs a separate copy of the input rows in field order.
"""
from xor_shift import Bits,dy
from slices import *
from long_tests import within


class Intervals:
    def __init__(self,t,bits,blocks,outer):
        self.t,self.C,self.bits,self.blocks=t,t.C,bits,blocks
        self.outer=outer
        self.m,self.k,self.h=vs(7250,3)
        self.a,self.b=vs(7290 if outer else 7253,2)
        self.x,self.y,self.j=vs(7292 if outer else 7255,3)
        self.n=t.p if outer else t.P
        self.D,self.P=t.D,t.P
        self.F,self.G=t.plain(self.k),t.plain(add(self.k,t.P))
        self.rows=[self.F,self.G]
        if outer:
            self.T=t.howmany(self.h)
            self.rows+=[self.T]
        else:
            self.S=t.read_score(self.h,W.Z)
            self.rows+=[self.S,self.S]
        d=len(self.rows)
        self.start,self.end,self.mid=[vs(7260+4*i,d) for i in range(3)]

    def width(self,s):return mul(s,self.P) if self.outer else s

    def positions(self,a,b):
        return [a,a,b] if self.outer else [a,a,b,add(self.P,b)]

    def reads(self,a,b,vs0):
        return [col.given(t,v) for col,t,v in zip(self.rows,self.positions(a,b),vs0)]

    def ends(self,s):
        a,b=self.a,self.b
        return self.reads(a,b,self.start),self.reads(add(a,self.width(s)),add(b,s),self.end)

    def inequality(self,s,A,B):
        if self.outer:
            f,g,t=A
            F,G,T=B
            return add(add(F,g),mul(self.P,t)),add(add(add(f,G),mul(s,self.t.err)),mul(self.P,T))
        f,g,v,w=A
        F,G,V0,W0=B
        return add(add(add(F,g),s),add(v,w)),add(add(f,G),add(V0,W0))

    def test(self,x,o,u):
        def hit(j):return reference_bit(self.t,o,j)
        return address_pair(probe(self.C,self.k,x),-probe(self.C,add(self.k,self.P),x),hit(u),hit(add(self.P,u)))

    def point(self,s,a,b):
        x,y,j=self.x,self.y,self.j
        n=self.width(s)
        if self.outer:
            slot=add(mul(j,self.P),y)
            match=self.bits.xor(n,self.m,x,slot)
            o=self.t.long_offset(self.h,add(b,j))
            return every([(x,n),(j,s),(y,self.P)],IF(match,self.test(add(a,x),o,y)))
        match=self.bits.xor(s,self.m,x,y)
        return every([(x,s),(y,s)],IF(match,self.test(add(a,x),self.h,add(b,y))))

    def guards(self,s):
        a,b=self.a,self.b
        out=[dy(s)]
        if self.outer:out.append(dy(self.width(s)))
        return [*out,LE(add(a,self.width(s)),self.D),LE(add(b,s),self.n),self.point(s,a,b)]

    def interval(self,s):
        A,B=self.ends(s)
        le=LE(*self.inequality(s,self.start,self.end))
        return every([(self.a,suc(self.D)),(self.b,suc(self.n))],
                     chain(*self.guards(s),schema([*A,*B],le)))

    def unit(self,s,e,la,lb,point):
        """Reduce length s=1 to the input of the one-step argument."""
        a,b=self.a,self.b
        A,B=self.ends(s)
        length=self.P if self.outer else W.O
        eq=self.C.norm(self.width(W.O),length)
        eq=trans(lift(flip(e),self.width),eq)
        ea=lift(eq,lambda i:add(a,i))
        eb=lift(flip(e),lambda i:add(b,i))
        la,lb=left(ea,la),left(eb,lb)
        shifted=[ea,ea,eb]
        if not self.outer:shifted.append(lift(eb,lambda j:add(self.P,j)))
        converted=[move_index(col,eq,val) for col,eq,val in zip(self.rows,shifted,B)]
        hit=rw(flip(e),lambda n:self.point(n,a,b),point)
        proof=self.one(la,lb,hit,A,converted)
        return rw(e,lambda v:LE(*self.inequality(v,self.start,self.end)),proof)

    def halve(self,s,r,e,power,large,point):
        """Split the input and target lengths at the same bit."""
        a,b=self.a,self.b
        bits=self.bits
        pr,lr=bits.halve(s,r,large,e)
        full=rw(flip(e),dy,power[0])
        half=bits.half(r,pr,full)
        n=self.width(r)
        if self.outer:
            pn=product(pr,self.C.high[3])
            eq=self.C.norm(self.width(twice(r)),twice(n))
            top=rw(eq,dy,rw(flip(e),lambda s:dy(self.width(s)),power[1]))
            child=bits.half(n,pn,top)
        else:
            pn,top,child=pr,full,half
        shifted=rw(flip(e),lambda s:self.point(s,a,b),point)
        x,y,j=self.x,self.y,self.j
        lx=hyp(LT(x,n))
        ly=hyp(LT(y,self.P if self.outer else r))
        slot=add(mul(j,self.P),y) if self.outer else y
        lj=hyp(LT(j,r))
        if self.outer:
            bound=H(pa(12,self.P,r),L(lift(pa(12,self.P,j),lambda k:add(k,y)),
                       within(self.C.high[3],lj,ly)))
        else:bound=ly
        match=hyp(bits.xor(n,self.m,x,slot))
        moves=split(law(self.blocks,self.m,n,x,slot,top,child,lx,bound,match),4)
        def inside(t,lt,r,pr,high):
            return D.add_l(r,lt) if high else lt_trans(lt,add_pos_left(r,pr))
        def direction(left,right,mask):
            xx=add(n,x) if left else x
            lxx=inside(x,lx,n,pn,left)
            mapped=use(moves[2*int(left)+int(right)],mask)
            if self.outer:
                jj=add(r,j) if right else j
                ljj=inside(j,lj,r,pr,right)
                lxx=H(flip(eq),lxx)
                mapped=rw(flip(eq),lambda t:bits.xor(t,self.m,xx,add(n,slot) if right else slot),mapped)
                if right:
                    show=self.C.norm(add(n,slot),add(mul(jj,self.P),y))
                    mapped=rw(show,lambda v:bits.xor(self.width(twice(r)),self.m,xx,v),mapped)
                test=use(many(shifted,(xx,lxx),(jj,ljj),(y,ly)),mapped)
                variables=[(x,n),(j,r),(y,self.P)]
                t=j
            else:
                yy=add(r,y) if right else y
                lyy=inside(y,ly,r,pr,right)
                test=use(many(shifted,(xx,lxx),(yy,lyy)),mapped)
                variables=[(x,n),(y,r)]
                t=y
            def output(u,v):
                if self.outer:return self.test(u,self.t.long_offset(self.h,v),y)
                return self.test(u,self.h,v)
            v=add(b,add(r,t)) if right else add(b,t)
            u=add(add(a,n),x) if left else add(a,x)
            if left:test=rw(flip(pa(2,a,n,x)),lambda z:output(z,v),test)
            if right:test=rw(flip(pa(2,b,r,t)),lambda z:output(u,z),test)
            return intro_all(variables,intro(match.f,test))
        return pr,lr,pn,[half,child] if self.outer else [half],direction

    def subdivide(self,s,r,e,power,large,la,lb,point,prior):
        a,b=self.a,self.b
        A,B=self.ends(s)
        pr,lr,pn,dy0,direction=self.halve(s,r,e,power,large,point)
        n=self.width(r)
        eq=trans(self.C.norm(twice(n),self.width(twice(r))),lift(e,self.width))
        def pieces(base,half,pos,whole,lim):
            last=trans(pa(2,base,half,half),lift(whole,lambda t:add(base,t)))
            big=left(flip(last),lim)
            small=le_le(weak_lt(add_pos_left(add(base,half),pos)),big)
            return small,big,last
        low_l,high_l,ea=pieces(a,n,pn,eq,la)
        low_r,high_r,eb=pieces(b,r,pr,e,lb)
        shifted=[ea,ea,eb]
        if not self.outer:shifted.append(lift(eb,lambda t:add(self.P,t)))
        end=[move_index(col,flip(eq),val) for col,eq,val in zip(self.rows,shifted,B)]
        lower=prior(r,lr)
        def together(*M):
            def step(left,right,mask):
                aa,bb=add(a,n) if left else a,add(b,r) if right else b
                aa0=D.bounded_succ(low_l) if left else hyp(LT(a,suc(self.D)))
                bb0=D.bounded_succ(low_r) if right else hyp(LT(b,suc(self.n)))
                valid=direction(left,right,mask)
                sub=apply(many(lower,(aa,aa0),(bb,bb0)),*dy0,
                          high_l if left else low_l,high_r if right else low_r,valid)
                begin=[*(M if left else A)[:2],*(M if right else A)[2:]]
                finish=[*(end if left else M)[:2],*(end if right else M)[2:]]
                return take(sub,*begin,*finish)
            def order(mask,flip_rows):
                lo=step(False,flip_rows,mask)
                hi=step(True,not flip_rows,mask)
                bound=self.C.derive(*self.inequality(twice(r),self.start,self.end),lo,hi)
                return rw(e,lambda u:LE(*self.inequality(u,self.start,self.end)),bound)
            return decide(self.bits.bit(self.m,n),lambda p:order(p,True),lambda p:order(p,False))
        indexes=self.positions(add(a,n),add(b,r))
        return read(list(zip(self.rows,indexes,self.mid)),together)

    def derive(self):
        k,s,r=vs(7272,3)
        def inv(b):return Ball(s,b,self.interval(s))
        base=intro_all([(s,W.Z)],absurd(hyp(LT(s,W.Z)),pa(5,s),self.interval(s)))
        below=hyp(LT(s,suc(k)))
        a,b=self.a,self.b
        guards=self.guards(s)
        *power,la,lb,point=given(guards)
        def smaller(r,lr):
            return inst(hyp(inv(k)),r,lt_le(lr,D.from_succ(s,k,below)))
        def large(gt):
            def half(_,e):return self.subdivide(s,r,e,power,gt,la,lb,point,smaller)
            return get(self.bits.split_length(s,power[0],gt),r,half)
        def impossible(low):
            bad=lt_le(low,one_le(proj(power[0],0)))
            return absurd(bad,pa(15,s),LE(*self.inequality(s,self.start,self.end)))
        answer=tri(W.O,s,large,lambda e:self.unit(s,e,la,lb,point),impossible)
        A,B=self.ends(s)
        step0=claim([*A,*B],answer)
        step1=intro_all([(a,suc(self.D)),(b,suc(self.n))],intros(guards,step0))
        step=intro_all([(s,suc(k))],check(self.interval(s),step1))
        main=induction(k,inv(k),base,step)
        return inst(at(main,suc(self.n)),self.n,next_gt(self.n))


class ScoreIntervals(Intervals):
    def __init__(self,t,bits,blocks):super().__init__(t,bits,blocks,False)

    def one(self,la,lb,hit,A,B):
        a,b=self.a,self.b
        z=W.Z
        yes=use(many(hit,(z,pa(6)),(z,pa(6))),self.bits.unit(self.m))
        yes=rw(pa(1,a),lambda t:self.test(t,self.h,add(b,z)),yes)
        yes=rw(pa(1,b),lambda t:self.test(a,self.h,t),yes)
        lp=lt_le(next_gt(b),lb)
        lx=lt_le(next_gt(a),la)
        last=move_index(self.S,flip(pa(2,self.P,b,W.O)),B[3])
        keys=[self.k,add(self.k,self.P)]
        raw=Indicator(self.C,lambda i:reference_bit(self.t,self.h,i))
        inds=[*[self.t.observed(k) for k in keys],raw,raw]
        valid=[lx,lx,lt_le(lp,D.in_sum(self.P,self.P)),D.add_l(self.P,lp)]
        idx=self.positions(a,b)
        def choose(i,selected):
            if i<4:return obtain(inds[i],idx[i],V(7275+i),lambda U:choose(i+1,selected+[U]))
            gain=self.t.collapse(yes,*selected)
            eqs=[]
            for j,col in enumerate(self.rows):
                eq=col.step(idx[j],valid[j],B[j] if j!=3 else last,A[j],selected[j])
                eqs.append(same_le(eq if j==0 else flip(eq)))
            return self.C.derive(*self.inequality(W.O,self.start,self.end),gain,*eqs)
        return choose(0,[])

    def lemma(self):
        return gens([self.m,self.k,self.h],self.derive())


def dy_factor(t,u,v,pu,pv,whole):
    """The divisor condition is inherited by either factor."""
    a,b=vs(240,2)
    la,lb,e,gt=given([LT(a,suc(u)),LT(b,suc(u)),EQ(mul(a,b),u),LT(W.O,a)])
    n=mul(u,v)
    au=le_le(D.from_succ(a,u,la),right(pa(12,v,u),D.factor(pv,u)))
    bv=t.C.adj(P.scale(v,D.from_succ(b,u,lb)),mul(b,v),n)
    data=many(proj(whole,1),(a,D.bounded_succ(au)),(mul(b,v),D.bounded_succ(bv)))
    same=trans(t.C.norm(mul(a,mul(b,v)),mul(mul(a,b),v)),lift(e,lambda q:mul(q,v)))
    proof=apply(data,same,gt)
    return check(dy(u),pair(pu,intro_all([(a,suc(u)),(b,suc(u))],intros([e.f,gt.f],proof))))


class SliceIntervals(Intervals):
    def __init__(self,t,bits,power):
        blocks=bits.blocks()
        super().__init__(t,bits,blocks,True)
        self.power=power
        self.inner=ScoreIntervals(t,bits,blocks)
        self.score=self.inner.lemma()
        self.p=t.p
        pp,pP=t.C.high[2:4]
        self.dp=dy_factor(t,self.p,self.P,pp,pP,power)
        self.dP=dy_factor(t,self.P,self.p,pP,pp,rw(pa(12,self.p,self.P),dy,power))
        i=V(7295)
        o=t.long_offset(self.h,i)
        self.controls=hyp(Ball(i,self.p,IF(t.qualified(o),t.certified(o))))
        stats('compare hits with both score columns within one slice')

    def at_zero(self,la,hit,A,B):
        """One matched row interval pays for one whole slice."""
        a,b=self.a,self.b
        x,y=self.inner.x,self.inner.y
        t=self.t
        o=t.long_offset(self.h,b)
        z,n=W.Z,self.P
        l=H(flip(self.C.norm(self.width(W.O),n)),hyp(LT(x,n)))
        ly=hyp(LT(y,n))
        cell=many(hit,(x,l),(z,pa(6)),(y,ly))
        matched=hyp(self.bits.xor(n,self.m,x,y))
        j=add(mul(z,n),y)
        span=self.width(W.O)
        proof=rw(self.C.norm(n,span),lambda v:self.bits.xor(v,self.m,x,y),matched)
        proof=rw(self.C.norm(y,j),lambda v:self.bits.xor(span,self.m,x,v),proof)
        result=use(cell,proof)
        result=rw(pa(1,b),lambda v:self.test(add(a,x),t.long_offset(self.h,v),y),result)
        result=rw(flip(eq0(y)),lambda v:self.test(add(a,x),o,v),result)
        points=intro_all([(x,n),(y,n)],intro(matched.f,result))
        seen=at(self.score,self.m,self.k,o)
        clause=many(seen,(a,hyp(LT(a,suc(self.D)))),(z,at(D.zgt,n)))
        compare=apply(clause,self.dP,la,left(flip(eq0(n)),pa(15,n)),points)
        S=t.read_score(o,z)
        def finish(Z,M,T):
            pre=move_index(S,flip(pa(1,n)),M)
            post=move_index(S,flip(eq0(n)),M)
            end=move_index(S,lift(flip(eq0(n)),lambda u:add(n,u)),T)
            proof=take(compare,A[0],A[1],Z,pre,B[0],B[1],post,end)
            le=self.C.derive(add(add(B[0][0],A[1][0]),n),add(add(A[0][0],B[1][0]),T[0]),
                             proof,pa(5,Z[0]))
            return claim([T],le)
        T=S.given(t.n,V(7298))
        return read([(S,z,V(7296)),(S,n,V(7297))],lambda Z,M:finish(Z,M,T))

    def one(self,la,lb,hit,A,B):
        b,t,n=self.b,self.t,self.P
        o=t.long_offset(self.h,b)
        lt=lt_le(next_gt(b),lb)
        compare=self.at_zero(la,hit,A,B)
        score=t.read_score(o,W.Z)
        C=self.C
        def got(U):
            gain=take(compare,U)
            def cost(p):
                inc=t.certificate_bit(self.h).value(b,p)
                eq=self.T.step(b,lt,B[2],A[2],inc)
                if p.f==t.certified(o):
                    cap=right(pa(10,t.n),score.bound_at(t.n,U))
                    bound=C.derive(U[0],add(add(n,t.err),mul(n,inc[0])),cap,pa(5,t.err))
                else:
                    large=hyp(LE(add(n,t.err),U[0]))
                    yes=give(t.qualified(o),U[0],U[1],pair(U[2],large))
                    small=prove_by_contra(large.f,use(inst(self.controls,b,lt),yes),p)
                    bound=C.adj(weak_lt(small),U[0],add(add(n,t.err),mul(n,inc[0])))
                return C.derive(*self.inequality(W.O,self.start,self.end),gain,bound,
                                P.scale(n,same_le(flip(eq))))
            return decide(t.certified(o),cost,cost)
        return read([(score,t.n,V(7299))],got)

    def inputs(self,m,k,h):
        x,y,j=self.x,self.y,self.j
        slot=add(mul(j,self.P),y)
        o=self.t.long_offset(h,j)
        pair0=address_pair(probe(self.C,k,x),-probe(self.C,add(k,self.P),x),reference_bit(self.t,o,y),reference_bit(self.t,o,add(self.P,y)))
        return every([(x,self.D),(j,self.p),(y,self.P)],IF(self.bits.xor(self.D,m,x,slot),pair0))

    def lemma(self):
        z,p,D0=W.Z,self.p,self.D
        pt=hyp(self.inputs(self.m,self.k,self.h))
        x,y,j=self.x,self.y,self.j
        lx,lj,ly=given([LT(x,D0),LT(j,p),LT(y,self.P)])
        slot=add(mul(j,self.P),y)
        match=self.bits.xor(D0,self.m,x,slot)
        body=use(many(pt,(x,lx),(j,lj),(y,ly)),hyp(match))
        o=self.t.long_offset(self.h,j)
        body=rw(flip(eq0(x)),lambda u:self.test(u,o,y),body)
        body=rw(flip(eq0(j)),lambda i:self.test(add(z,x),self.t.long_offset(self.h,i),y),body)
        at0=intro_all([(x,D0),(j,p),(y,self.P)],intro(match,body))
        base=many(self.derive(),(z,at(D.zgt,D0)),(z,at(D.zgt,p)))
        result=apply(base,self.dp,self.power,left(flip(eq0(D0)),pa(15,D0)),
                     left(flip(eq0(p)),pa(15,p)),at0)
        X,Y,Z=self.reads(D0,p,self.end)
        def begin(A,B,Q):
            X0,Y0=move_index(self.F,flip(eq0(D0)),X),move_index(self.G,flip(eq0(D0)),Y)
            Z0=move_index(self.T,flip(eq0(p)),Z)
            le=take(result,A,B,Q,X0,Y0,Z0)
            return self.C.derive(X[0],add(add(Y[0],mul(p,self.t.err)),mul(self.P,Z[0])),
                                 le,same_le(self.F.zero(A)),pa(5,B[0]),pa(5,mul(self.P,Q[0])))
        answer=read([(col,z,v) for col,v in zip(self.rows,self.start)],begin)
        stats('compare whole intervals of slices through the same XOR shift')
        return close([self.m,self.k,self.h],[self.controls,pt],claim([X,Y,Z],answer))

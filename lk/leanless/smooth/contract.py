"""One list balances all cyclic translates of a bounded family of rows.
The origin of each aggregate C is an input to the lemma. The contraction
uses only its zero and step equations, not an estimate of the full sum.
"""
from leanless.smooth.tools import *
from leanless.smooth.balance import Matrix
from leanless.cyclic import red,code
import amplify as amp


def raw(*args):
    v,*tail=args
    for a in tail:
        c=add(v,a)
        v=add(mul(c,c),a)
    return v


def coord(V,i,a,b):return add(mul(add(mul(i,V),a),V),b)


def pair_bound(d,i,r,limit,p,li,lr):
    high=D.under(d,code(d,i,r),p,i,r,lr,refl(code(d,i,r)))[1]
    return lt_le(high,D.times_l(p,lt0(li)))


def parts_equal(d,p,u,r,v,s,l0,l1,eq):
    return amp.identify(d,code(d,u,r),p,u,r,v,s,l0,l1,refl(code(d,u,r)),eq)


def testF(l,z,x,y):return R(twice(raw(l,add(x,z))),y)
def testC(s,l,x,i,y):return R(suc(twice(raw(s,l,x,i))),y)


class Table:
    def __init__(self,T,n,D0,m,r,V,w,F=testF,C=testC):
        self.T,self.n,self.d,self.m,self.r,self.V,self.w=T,n,D0,m,r,V,w
        self.F,self.C=F,C
        self.B=T.b
        self.rows=mul(n,D0)
        self.positive=hyp(LT(W.Z,n))
        self.pv=hyp(LT(W.Z,V))
        self.mh=hyp(LE(m,T.h))
        self.nb=hyp(LE(n,T.b))
        self.conditions=[self.positive,self.pv,self.mh,self.nb]
        self.create()

    def create(self):
        T,n,d,m,r,V,w,B=self.T,self.n,self.d,self.m,self.r,self.V,self.w,self.B
        F,C=self.F,self.C
        l,z,x,a,b,y,v,t,s,i,u,p=vs(300,12)
        Z,O=W.Z,W.O
        rows=[(l,d),(z,B),(x,n)]
        ff=F(l,z,x,a)
        self.full=hyp(every(rows,Bex(a,V,ff)))
        self.single=hyp(every([*rows,(a,V),(b,V)],chain(ff,F(l,z,x,b),EQ(a,b))))
        self.gap=hyp(every([*rows,(y,n),(a,V),(b,V)],chain(ff,F(l,z,y,b),LE(a,add(w,b)))))
        self.turn=hyp(A(v,every([*rows,(y,n),(t,B),(a,V)],chain(red(n,add(x,v),y),
                     red(n,add(z,v),t),F(l,z,y,a),F(l,t,x,a)))))
        rb=[(s,T.size),(l,d),(x,n)]
        c=C(s,l,x,i,p)
        self.exists=hyp(every([*rb,(i,suc(m))],Bex(p,B,c)))
        self.unique=hyp(every([*rb,(i,suc(m)),(p,B),(u,B)],chain(c,C(s,l,x,i,u),EQ(p,u))))
        self.init=hyp(every([*rb,(p,B)],IF(C(s,l,x,Z,p),EQ(p,Z))))
        self.inc=hyp(every([*rb,(i,m),(z,B),(a,V),(p,B),(u,B)],chain(
              T.read(s,suc(i),z),ff,c,C(s,l,x,suc(i),u),EQ(u,add(p,a)))))
        self.assumptions=[self.full,self.single,self.gap,self.turn,self.exists,self.unique,self.init,self.inc]

    def ready(self):
        self.rm,self.rm1,self.pr,self.lifts,self.link,*_=split(reuse.copy('narrow/cyclic'),8)
        return self

    def position(self,li):
        return add_lt(lt_le(li,self.mh),W.O)

    def column(self,ls,ll,lx,li):
        return many(self.exists,*[(D.data(j)[0],j) for j in [ls,ll,lx,li]])

    def csame(self,ls,ll,lx,li,la,lb,e,f):
        return apply(many(self.unique,*[(D.data(j)[0],j) for j in [ls,ll,lx,li,la,lb]]),e,f)

    def entry(self,ll,lz,lx):
        return many(self.full,*[(D.data(j)[0],j) for j in [ll,lz,lx]])


class Move:
    def __init__(self,A,T0,Q,N):
        self.A=A
        self.T0,self.Q,self.N=T0,Q,N
        self.qroom=hyp(LT(Q,T0.b))
        self.mh=hyp(LE(A.m,T0.h))
        self.budget=[self.qroom,self.mh]
        self.norm,self.adj,self.derive=setup_normal([A.m,A.r,A.w])

    def cell(self,s,v,l,x,i,a,b):
        A=self.A
        z,y=vs(326,2)
        return some([(z,A.B),(y,A.n)],conj(A.T.read(s,suc(i),z),red(A.n,add(x,v),y),
                         A.F(l,z,y,a),A.F(l,z,x,b)))

    def atom(self,s,v,j,k):
        A=self.A
        l,x,i,a,b=vs(320,5)
        return some([(l,A.d),(x,A.n),(i,A.m),(a,A.V),(b,A.V)],conj(EQ(j,code(A.n,l,x)),
                     EQ(k,coord(A.V,i,a,b)),self.cell(s,v,l,x,i,a,b)))

    def matrix(self,s,v):
        A=self.A
        return Matrix(self.T0,self.Q,A.m,A.r,A.rows,A.w,A.V,lambda j,k:self.atom(s,v,j,k))

    def pre(self):
        A=self.A
        s,v=vs(332,2)
        return A_univ(v,Ball(s,A.T.size,self.matrix(s,v).outcome(self.N)))

    def decode(self):
        A=self.A
        n,V,m=A.n,A.V,A.m
        s,v,l,x,i,a,b=vs(330,7)
        l1,x1,i1,a1,b1=vs(340,5)
        lx,la,lb=given([LT(x,n),LT(a,V),LT(b,V)])
        entry=hyp(self.matrix(s,v).value(code(n,l,x),i,a,b))
        def unpack(ll,lx1,li,la1,lb1,first,second,cell):
            ql,qx=parts_equal(n,A.positive,l,x,l1,x1,lx,lx1,first)
            eq=self.norm
            second=combine(eq(code(V,code(V,i,a),b),coord(V,i,a,b)),second,eq(coord(V,i1,a1,b1),code(V,code(V,i1,a1),b1)))
            mid,qb=parts_equal(V,A.pv,code(V,i,a),b,code(V,i1,a1),b1,lb,lb1,second)
            qi,qa=parts_equal(V,A.pv,i,a,i1,a1,la,la1,mid)
            g=rw(flip(ql),lambda j:self.cell(s,v,j,x1,i1,a1,b1),cell)
            g=rw(flip(qx),lambda j:self.cell(s,v,l,j,i1,a1,b1),g)
            g=rw(flip(qi),lambda j:self.cell(s,v,l,x,j,a1,b1),g)
            g=rw(flip(qa),lambda j:self.cell(s,v,l,x,i,j,b1),g)
            return rw(flip(qb),lambda j:self.cell(s,v,l,x,i,a,j),g)
        self.decode0=close([s,v,l,x,i,a,b],[lx,la,lb,entry],peel(entry,[l1,x1,i1,a1,b1],3,unpack))
        # Unpack once more, with actual shift and neighbouring translation.
        z,y,z1,y1=vs(345,4)
        ls,li,ll,lz,ly=given([LT(s,A.T.size),LT(i,m),LT(l,A.d),LT(z,A.B),LT(y,n)])
        lookup=hyp(A.T.read(s,suc(i),z))
        turn=hyp(red(n,add(x,v),y))
        def fix(lz1,ly1,lookup0,turn0,fa,fb):
            eq=A.T.same(ls,A.position(li),lz1,lz,lookup0,lookup)
            eq1=law(A.rm1,n,add(x,v),y1,y,A.positive,turn0,turn)
            za=rw(eq,lambda z:A.F(l,z,y1,a),fa)
            return pair(rw(eq1,lambda y:A.F(l,z,y,a),za),rw(eq,lambda z:A.F(l,z,x,b),fb))
        have=law(self.decode0,s,v,l,x,i,a,b,lx,la,lb,entry)
        self.extract=close([s,v,l,x,i,a,b,z,y],[ls,li,lx,lz,ly,la,lb,lookup,turn,entry],
                         peel(have,[z1,y1],4,fix))
        def establish(lz,look,ly,turn):
            def got(la,fa,lb,fb):
                M=self.matrix(s,v)
                location=code(n,l,x)
                cell=intro_exists(self.cell(s,v,l,x,i,a,b),[(z,lz),(y,ly)],pack(look,turn,fa,fb))
                k=coord(V,i,a,b)
                one=intro_exists(M.value(location,i,a,b),[(l,ll),(x,lx),(i,li),(a,la),(b,lb)],pack(refl(location),refl(k),cell))
                first=law(A.gap,l,ll,z,lz,x,lx,y,ly,b,lb,a,la,fb,fa)
                second=law(A.gap,l,ll,z,lz,y,ly,x,lx,a,la,b,lb,fa,fb)
                c,d=vs(1305,2)
                lc,ld,other=given([LT(c,V),LT(d,V),M.value(location,i,c,d)])
                ra,rb=split(law(self.extract,s,v,l,x,i,c,d,z,y,ls,li,lx,lz,ly,lc,ld,look,turn,other))
                ua=law(A.single,l,ll,z,lz,y,ly,c,lc,a,la,ra,fa)
                ub=law(A.single,l,ll,z,lz,x,lx,d,ld,b,lb,rb,fb)
                unique=intro_all([(c,V),(d,V)],intro(other.f,pair(ua,ub)))
                return intro_exists(M.valid(location,i),[(a,la),(b,lb)],pack(one,first,second,unique))
            return get(A.entry(ll,lz,ly),a,lambda la,fa:get(A.entry(ll,lz,lx),b,lambda lb,fb:got(la,fa,lb,fb)))
        data=get(A.T.at(ls,A.position(li)),z,lambda lz,f:get(law(A.rm,n,add(x,v),A.positive),y,
                 lambda ly,g:establish(lz,f,ly,g)))
        block=intro_all([(i,m)],data)
        rule=gen(W.V(1202),at(block,W.V(1202)))
        self.ready=close([s,v,l,x],[ls,ll,lx],check(self.matrix(s,v).ready(code(n,l,x)),rule))
        return self

    def changed(self,s,v,w,i,t):
        A=self.A
        z=W.V(355)
        b=self.matrix(s,v).spell.bit(w,i)
        return Bex(z,A.B,AND(A.T.read(s,suc(i),z),OR(
                    AND(b,red(A.n,add(z,v),t)),AND(-b,EQ(t,z)))))

    def move(self):
        A=self.A
        T=A.T
        s,v,w,z,u=vs(356,5)
        ls=hyp(LT(s,T.size))
        def cell(i,t):return self.changed(s,v,w,i,t)
        def exists(i,li,x,fn):
            formula=Bex(x,A.B,cell(i,x))
            def old(lz,entry):
                flag=self.matrix(s,v).spell.bit(w,i)
                def choose(yes):
                    def new(lu,r):
                        branch=ors(pair(yes,r),AND(-flag,EQ(u,z)),True)
                        target=give(cell(i,u),z,lz,pair(entry,branch))
                        return give(formula,u,lt_le(lu,A.nb),target)
                    return get(law(A.rm,A.n,add(z,v),A.positive),u,new)
                def keep(no):
                    branch=ors(pair(no,refl(z)),AND(flag,red(A.n,add(z,v),z)),False)
                    return give(formula,z,lz,give(cell(i,z),z,lz,pair(entry,branch)))
                return decide(flag,choose,keep)
            full=get(T.at(ls,A.position(li)),z,old)
            return get(full,x,fn)
        self.next=close([s,v,w],[ls],T.comprehension(A.m,A.mh,cell,exists,365))
        return self

    def aligned(self):
        A=self.A
        T,B,m,n,V=A.T,A.B,A.m,A.n,A.V
        s,t,v,w,l,x,y,i,z,h,a,b=vs(375,12)
        ls,lt,ll,lx,ly,li,la,lb=given([LT(s,T.size),LT(t,T.size),LT(l,A.d),LT(x,n),LT(y,n),
                                             LT(i,m),LT(a,V),LT(b,V)])
        rot=hyp(red(n,add(x,v),y))
        M=self.matrix(s,v)
        hit=hyp(M.value(code(n,l,x),i,a,b))
        out=hyp(Bex(W.V(369),B,AND(T.read(t,suc(i),W.V(369)),self.changed(s,v,w,i,W.V(369)))))
        flag=M.spell.bit(w,i)
        def new(lh,num):
            cur,source=split(num)
            def got(lz,data):
                old,choice=split(data)
                one,two=split(law(self.extract,s,v,l,x,i,a,b,z,y,ls,li,lx,lz,ly,la,lb,old,rot,hit))
                def step(ls,x,lx,z,lz,a,la,p,lp,q,lq,read,f,ca,cb):
                    return law(A.inc,D.data(ls)[0],ls,l,ll,x,lx,i,li,z,lz,a,la,p,lp,q,lq,read,f,ca,cb)
                p,q,P0,Q0,c,d=vs(387,6)
                ps=[(k,B) for k in (p,q,P0,Q0,c,d)]
                lp,lq,lp0,lq0,lc,ld=[hyp(LT(k,B)) for k,_ in ps]
                C=A.C
                guards=given([C(s,l,y,i,p),C(s,l,y,suc(i),q),C(s,l,x,i,P0),C(s,l,x,suc(i),Q0),
                                C(t,l,x,i,c),C(t,l,x,suc(i),d)])
                first=step(ls,y,ly,z,lz,a,la,p,lp,q,lq,old,one,*guards[:2])
                second=step(ls,x,lx,z,lz,b,lb,P0,lp0,Q0,lq0,old,two,*guards[2:4])
                def advance(yes):
                    chosen,item=split(hyp(D.data(choice)[0 if yes else 1]))
                    if yes:now=law(A.turn,v,l,ll,z,lz,x,lx,y,ly,h,lh,a,la,rot,item,one)
                    else:now=rw(flip(item),lambda u:A.F(l,u,x,b),two)
                    eq=step(lt,x,lx,h,lh,a if yes else b,la if yes else lb,c,lc,d,ld,cur,now,*guards[4:])
                    fail=absurd(chosen,hyp(-chosen.f),EQ(d,add(c,b if yes else a)))
                    return pair(intro(flag,eq if yes else fail),intro(-flag,fail if yes else eq))
                both=cases(choice,advance(True),advance(False))
                return intro_all(ps,intros([g.f for g in guards],pack(first,second,both)))
            return get(source,z,got)
        raw=get(out,h,new)
        self.pair=close([s,t,v,w,l,x,y,i,a,b],[ls,lt,ll,lx,ly,li,la,lb,rot,hit,out],raw)
        return self

    def update(self,s,t,v,w):
        k,h=W.V(366),W.V(369)
        A=self.A
        return Ball(k,A.m,Bex(h,A.B,AND(A.T.read(t,suc(k),h),self.changed(s,v,w,k,h))))

    def combine(self):
        A=self.A
        T,B,m,n,V=A.T,A.B,A.m,A.n,A.V
        Z,O=W.Z,W.O
        s,t,v,w,l,x,y,ts,tc=vs(430,9)
        ls,lt,ll,lx,ly,lsum,lpay=given([LT(s,T.size),LT(t,T.size),LT(l,A.d),LT(x,n),LT(y,n),
                                             LT(ts,self.T0.size),LT(tc,self.T0.size)])
        rot=hyp(red(n,add(x,v),y))
        change=hyp(self.update(s,t,v,w))
        M=self.matrix(s,v)
        R0=code(n,l,x)
        k=W.V(229)
        history=hyp(Ball(k,m,M.payment(R0,k,ts,tc,w)))
        sex,cex=given([self.T0.read(d,Z,Z) for d in (ts,tc)])
        i,p,q,c,u,d=vs(440,6)
        bounds=[(h,B) for h in (p,q,c)]+[(u,self.Q),(d,self.Q)]
        def input0(i):
            return [A.C(s,l,y,i,p),A.C(s,l,x,i,q),A.C(t,l,x,i,c),
                      self.T0.read(ts,i,u),self.T0.read(tc,i,d)]
        def inv(i):
            return IF(LE(i,m),every(bounds,chain(*input0(i),AND(EQ(u,add(p,q)),EQ(d,c)))))
        def wrap(i,th):
            return intro(LE(i,m),intro_all(bounds,intros(input0(i),th)))
        lp,lq,lc,lu,ld=given([LT(j,b) for j,b in bounds])
        def same(ls,li,la,lb,u,v):
            return self.T0.same(ls,li,lt_trans(la,self.qroom),lt_trans(lb,self.qroom),u,v)
        def initial():
            a,b,e,ua,da=given(input0(Z))
            small=hyp(LT(Z,self.Q))
            def at0(z,lz,x,lx,p,lp,tag):return law(A.init,z,lz,l,ll,x,lx,p,lp,tag)
            p0=at0(s,ls,y,ly,p,lp,a)
            q0=at0(s,ls,x,lx,q,lq,b)
            c0=at0(t,lt,x,lx,c,lc,e)
            hit=at(D.zgt,self.T0.h)
            zero1=same(lsum,hit,lu,small,ua,sex)
            zero2=same(lpay,hit,ld,small,da,cex)
            return wrap(Z,pair(combine(zero1,flip(pa(1,Z)),flip(P.both(p0,q0,add))),trans(zero2,flip(c0))))
        high=hyp(LE(suc(i),m))
        li=lt_le(at(D.gt,i),high)
        lj=under(le_le(high,self.mh))
        prior=use(hyp(inv(i)),weak_lt(li))
        a1,b1,e1,u1,d1=given(input0(suc(i)))
        u0,up,d0,dp,a,b,p0,q0,c0=vs(450,9)
        def use_entry(lu0,lup,ld0,ldp,la,lb,r0,r1,h0,h1,hit,addall,plus,minus):
            eu=same(lsum,lj,lup,lu,r1,u1)
            ed=same(lpay,lj,ldp,ld,h1,d1)
            def got(lp0,ap,lq0,bq,lc0,cp):
                sum0,sel0=split(law(prior,p0,lp0,q0,lq0,c0,lc0,u0,lu0,d0,ld0,ap,bq,cp,r0,h0))
                step=law(self.pair,s,t,v,w,l,x,y,i,a,b,ls,lt,ll,lx,ly,li,la,lb,rot,hit,inst(change,i,li))
                pp,qq,cc0,cc1=split(law(step,p0,lp0,p,lp,q0,lq0,q,lq,c0,lc0,c,lc,ap,a1,bq,b1,cp,e1),4)
                total=combine(flip(eu),addall,lift(sum0,lambda z:add(z,add(a,b))),four(p0,q0,a,b),flip(P.both(pp,qq,add)))
                def match(bit,choose):
                    here=use(plus if bit else minus,choose)
                    there=use(cc0 if bit else cc1,choose)
                    return combine(flip(ed),here,lift(sel0,lambda z:add(z,a if bit else b)),flip(there))
                sel=decide(M.spell.bit(w,i),lambda e:match(True,e),lambda e:match(False,e))
                return pair(total,sel)
            def old0(lp0,ap):
                def old1(lq0,bq):
                    return get(A.column(lt,ll,lx,lt_trans(li,at(D.gt,m))),c0,
                        lambda lc0,cp:got(lp0,ap,lq0,bq,lc0,cp))
                return get(A.column(ls,ll,lx,lt_trans(li,at(D.gt,m))),q0,old1)
            return get(A.column(ls,ll,ly,lt_trans(li,at(D.gt,m))),p0,old0)
        data=peel(inst(history,i,li),[u0,up,d0,dp,a,b],8,use_entry)
        ret=law(induction(i,inv(i),initial(),wrap(suc(i),data)),m,pa(15,m))
        self.ledger=close([s,t,v,w,l,x,y,ts,tc],[ls,lt,ll,lx,ly,lsum,lpay,rot,change,sex,cex,history],ret)
        return self

    def local(self,s,t,v):
        A=self.A
        m,n,B=A.m,A.n,A.B
        l,x,y,p,q,c=vs(460,6)
        upper=mul(A.r,twice(c))
        before=mul(A.r,add(p,q))
        cost=twice(mul(m,A.w))
        return every([(l,A.d),(x,n),(y,n),(p,B),(q,B),(c,B)],
                chain(red(n,add(x,v),y),A.C(s,l,y,m,p),A.C(s,l,x,m,q),A.C(t,l,x,m,c),
                AND(LE(upper,add(before,cost)),LE(before,add(upper,cost)))))

    def step(self):
        A=self.A
        s,t,v,w=vs(466,4)
        l,x,y,p,q,c=vs(460,6)
        ls,lt=given([LT(a,A.T.size) for a in [s,t]])
        n,m,B=A.n,A.m,A.B
        row=code(n,l,x)
        args=[(l,A.d),(x,n),(y,n),(p,B),(q,B),(c,B)]
        ll,lx,ly,lp,lq,lc=given([LT(i,j) for i,j in args])
        hs=given([red(n,add(x,v),y),A.C(s,l,y,m,p),A.C(s,l,x,m,q),A.C(t,l,x,m,c)])
        rot,ap,bq,cc=hs
        choice=law(hyp(self.pre()),v,s,ls)
        ts,tc,u,d=vs(470,4)
        t0=W.V(473)
        output=Bex(t0,A.T.size,self.local(s,t0,v))
        def select(lw,available):
            def got(lt,info):
                change=check(self.update(s,t,v,w),proj(info,1))
                ready=law(self.ready,s,v,l,x,ls,ll,lx)
                lim=pair_bound(n,l,x,A.d,A.positive,ll,lx)
                facts=law(available,row,lim,ready)
                def total(lsum,lpay,lu,ld,sex,cex,sp,cp,trace,up,down):
                    align=law(self.ledger,s,t,v,w,l,x,y,ts,tc,ls,lt,ll,lx,ly,lsum,lpay,rot,change,sex,cex,trace)
                    u0,d0=split(law(align,p,lp,q,lq,c,lc,u,lu,d,ld,ap,bq,cc,sp,cp))
                    e=lift(u0,lambda j:mul(A.r,j))
                    f=lift(d0,lambda j:mul(A.r,twice(j)))
                    return pair(left(f,right(lift(e,lambda k:add(k,twice(mul(m,A.w)))),up)),
                                left(e,right(lift(f,lambda k:add(k,twice(mul(m,A.w)))),down)))
                body=peel(facts,[ts,tc,u,d],7,total)
                fact0=intro_all(args,intros([g.f for g in hs],body))
                return give(output,t,lt,check(self.local(s,t,v),fact0))
            return get(law(self.next,s,v,w,ls),t,got)
        self.smooth=close([v,s],[ls],get(choice,w,select))
        return self


A_univ=A


def test():
    start('contract')
    X=vs(400,4)
    T=Tape(X)
    n,d,m,r,V,w=terms=vs(404,6)
    T0=Tape(vs(410,4))
    Q,N=vs(414,2)
    U=Table(T,n,d,m,r,V,w).ready()
    a=Move(U,T0,Q,N)
    a.decode().move().aligned().combine().step()
    formula=a.smooth
    finish(close([*X,*terms,*T0.pars,Q,N],[*T.assumptions,*U.conditions,*U.assumptions,*T0.assumptions,*a.budget,LT(W.Z,Q),a.pre()],formula))


if __name__=='__main__':test()

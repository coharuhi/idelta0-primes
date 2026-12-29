"""Binary paths for the small pigeonhole principle. Generates primitive LK."""
from common import *
import polynomial as P
import reuse
from pathlib import Path
import amplify as amp


def vs(i,n):
    return [V(j) for j in range(i,i+n)]


def some(xs,body):
    for x,b in reversed(xs):
        body=Bex(x,b,body)
    return body


def every(xs,body):
    for x,b in reversed(xs):
        body=Ball(x,b,body)
    return body


def many(p,*args):
    for t,b in args:
        p=inst(p,t,b)
    return p


def ors(p,q,first=True):
    a,b=(p.f,q) if first else (q,p.f)
    return Fact(OR(a,b),p.ctx,line('or',line('w',p.n,q),a,b))


def decide(f,yes,no):
    return cases(fact(OR(f,-f),line('or',identity(f),f,-f)),yes(hyp(f)),no(hyp(-f)))


def setup_tiny(path, holes=None):
    global Z,O,two,h,A0,U,M,K,B,L,T,frame,seed,upd,single,total,core,big,broom,bpos,ht,wt,tb,top,tick,Q,small,qroom
    setup(str(path))
    W.subst_lemma=cache(W.subst_lemma)
    P.init()
    Z,O,two=W.Z,W.O,twice(W.O)
    h,A0,U,M,B,L,T=vs(80,7)
    Q=V(97) if holes is None else twice(V(holes))
    K=mul(A0,U)
    source=at(reuse.copy('curves/tape'),h,A0,U,M)
    frame=[]
    for _ in range(4):
        cond=-W.expr[source.f][1]
        frame.append(cond)
        source=use(source,hyp(cond))
    seed,upd,single,total=split(source,4)
    core=total.f
    for _ in range(2):
        core=W.expr[-core][2]
        core=W.expr[-core][2]
    core=-W.expr[-W.expr[core][2]][2]
    assert total.f==Ball(V(8),K,Ball(V(9),suc(h),Bex(V(5),A0,core)))
    big=hyp(LT(O,B))
    small=hyp(LE(B,Q))
    qroom=hyp(LT(Q,A0))
    broom=le_lt(small,qroom) if holes is None else hyp(LT(B,A0))
    bpos=lt_trans(pa(6),big)
    ht=hyp(LE(L,h))
    wt=hyp(LT(T,K))
    tb=hyp(read(T,Z,O))
    top=hyp(read(T,L,Q))
    i,x,y=vs(87,3)
    tick=hyp(Ball(i,L,some([(x,suc(Q)),(y,suc(Q))],conj(read(T,i,x),read(T,suc(i),y),EQ(y,twice(x))))))


def read(w,i,v):
    return W.sub(W.sub(W.sub(core,V(8),w),V(9),i),V(5),v)


def same(w,lw,i,li,x,lx,y,ly,p,q):
    return apply(many(single,(w,lw),(i,li),(x,lx),(y,ly)),p,q)


def stored(w,lw,i,li,x,lx):
    return many(upd,(i,li),(w,lw),(x,lx))


def preserve(f,j,lj,t,lt,p):
    return use(many(f,(j,lj),(t,lt)),p)


def write0(t,lt):
    return inst(seed,t,lt)


def room(l):
    return lt_trans(l,broom)


def within(l):
    return lt_le(l,D.discard(Q,A0,qroom))


def at_most(k,le):
    return D.bounded_succ(le_le(le,ht))


def oneup(k,l):
    return D.bounded_succ(lt_le0(k,l))


def lt_le0(k,l):
    return le_le(D.discard(k,L,l),ht)


def lower(k,l):
    return lt_le(l,ht)


def digit(x,b):
    return add(twice(x),b)


def select(z,b):
    return add(mul(B,b),z)


def push(a,b,z):
    return R(select(a,b),z)


def split_last(y,x,b,fn):
    def div(_,lb,e):
        eq=P.link(e,lift(P.identity_eq(mul(two,x),twice(x)),lambda t:add(t,b)))
        return fn(lb,eq)
    return wrap_ex(at(use(at(D.div,two),at(D.zgt,O)),y),[x,b],div)


def half_bound(y,x,b,ly,lb,e):
    return le_lt(
         le_le(D.in_sum(x,x),right(flip(e),D.in_sum(twice(x),b))),ly)


def unique_digit(y,x,b,u,v,lb,lv,e,f):
    def canonical(q,r,p):
        return trans(p,lift(P.identity_eq(twice(q),mul(two,q)),lambda t:add(t,r)))
    pos=at(D.zgt,O)
    a,c=canonical(x,b,e),canonical(u,v,f)
    sameq=D.compare(pos,x,u,*D.under(two,y,pos,x,b,lb,a),*D.under(two,y,pos,u,v,lv,c))
    nr=cancel_left(combine(flip(a),c,lift(flip(sameq),lambda k:add(mul(two,k),v))),b,v)
    return sameq,nr


class History:
    """Trace of an automaton. Each transition appends one binary digit to the first tape."""
    def __init__(self,source,offset,timed=False):
        self.step=source if timed else lambda j,*args:source(*args)
        self.names=vs(offset,7)
        self.offset=offset
        self.zero=self.base_rule()
        self.more=self.forward()
        self.less=self.backward()

    def edge(self,s,t,i):
        _,_,_,x,a,y,z=self.names
        return some([(q,B) for q in (x,a,y,z)],conj(read(s,i,x),read(t,i,a),
                  read(s,suc(i),y),read(t,suc(i),z),self.step(i,x,a,y,z)))

    def trace(self,s,t,j):
        i=self.names[2]
        return Ball(i,j,self.edge(s,t,i))

    def run(self,u,j,x,z):
        s,t=self.names[:2]
        return some([(s,K),(t,K)],conj(read(s,Z,Z),read(t,Z,u),self.trace(s,t,j),
                                 read(s,j,x),read(t,j,z)))

    def base_rule(self):
        u,x,z,s,t,i=vs(114,6)
        lu,lx,lz=[hyp(LT(q,B)) for q in (u,x,z)]
        def initial(ls,rs):
            def second(lt,rt):
                tr=intro_all([(i,Z)],absurd(hyp(LT(i,Z)),pa(5,i),self.edge(s,t,i)))
                tr=rename_all(tr,self.names[2])
                return intro_exists(self.run(u,Z,Z,u),[(s,ls),(t,lt)],pack(rs,rt,tr,rs,rt))
            return get(write0(u,room(lu)),t,second)
        base=get(write0(Z,room(bpos)),s,initial)
        p=hyp(self.run(u,Z,x,z))
        def inv(ls,lt,g):
            s0,t0,_,sx,tz=split(g,5)
            root=at(D.zgt,h)
            return pair(same(s,ls,Z,root,x,room(lx),Z,room(bpos),sx,s0),
                     same(t,lt,Z,root,z,room(lz),u,room(lu),tz,t0))
        no=wrap_ex(p,[s,t],inv)
        return intro_all([(u,B)],pair(base,intro_all([(x,B),(z,B)],intro(p.f,no))))

    def forward(self):
        u,j,x,a,y,z,s,t,s1,t1,i=vs(114,11)
        lu,lx,la,ly,lz=[hyp(LT(q,B)) for q in (u,x,a,y,z)]
        lj=hyp(LT(j,h))
        p=hyp(self.run(u,j,x,a))
        step=hyp(self.step(j,x,a,y,z))
        def got(ls,lt,info):
            sz,tz,old,sx,ta=split(info,5)
            def first(ls1,g1):
                sy,f1=split(g1)
                def second(lt1,g2):
                    tz1,f2=split(g2)
                    def keep(f,k,lk,v,lv,val):
                        return preserve(f,k,lk,v,room(lv),val)
                    lo=at(D.gt,j)
                    xs=keep(f1,j,lo,x,lx,sx)
                    aa=keep(f2,j,lo,a,la,ta)
                    end=intro_exists(self.edge(s1,t1,j),[(x,lx),(a,la),(y,ly),(z,lz)],pack(xs,aa,sy,tz1,step))
                    low=at(D.zgt,j)
                    begin=keep(f1,Z,low,Z,bpos,sz)
                    begin2=keep(f2,Z,low,u,lu,tz)
                    li=hyp(LT(i,j))
                    def move(lw,lb,lv,lc,o):
                        w,b,v,c=vs(126,4)
                        ws,bt,vs0,ct,st=split(o,5)
                        li0=lt_trans(li,lo)
                        li1=add_lt(li,O)
                        data=pack(keep(f1,i,li0,w,lw,ws),keep(f2,i,li0,b,lb,bt),
                            keep(f1,suc(i),li1,v,lv,vs0),keep(f2,suc(i),li1,c,lc,ct),st)
                        return intro_exists(self.edge(s1,t1,i),[(w,lw),(b,lb),(v,lv),(c,lc)],data)
                    old0=wrap_ex(inst(old,i,li),vs(126,4),move)
                    atj=rw(flip(hyp(EQ(i,j))),lambda k:self.edge(s1,t1,k),end)
                    tr=cases(use(at(D.last,i,j),hyp(LT(i,suc(j)))),old0,atj)
                    tr=rename_all(intro_all([(i,suc(j))],tr),self.names[2])
                    return intro_exists(self.run(u,suc(j),y,z),[(s1,ls1),(t1,lt1)],
                                      pack(begin,begin2,tr,sy,tz1))
                return get(stored(t,lt,j,lj,z,room(lz)),t1,second)
            return get(stored(s,ls,j,lj,y,room(ly)),s1,first)
        return gen(j,intro(lj.f,intro_all([(q,B) for q in (u,x,a,y,z)],
                     intros([p.f,step.f],wrap_ex(p,[s,t],got)))))

    def backward(self):
        u,j,x,a,y,z,s,t,v,w,i=vs(114,11)
        lu,ly,lz=[hyp(LT(q,B)) for q in (u,y,z)]
        lj=hyp(LT(j,h))
        p=hyp(self.run(u,suc(j),y,z))
        goal=some([(x,B),(a,B)],AND(self.run(u,j,x,a),self.step(j,x,a,y,z)))
        def got(ls,lt,info):
            sz,tz,old,sy,tt=split(info,5)
            ii=self.names[2]
            tr=intro_all([(ii,j)],inst(old,ii,lt_trans(hyp(LT(ii,j)),at(D.gt,j))))
            def last(lx,la,lv,lw,o):
                sx,ta,sv,tw,step=split(o,5)
                li=add_lt(lj,O)
                yy=same(s,ls,suc(j),li,v,room(lv),y,room(ly),sv,sy)
                zz=same(t,lt,suc(j),li,w,room(lw),z,room(lz),tw,tt)
                st=rw(zz,lambda e:self.step(j,x,a,y,e),rw(yy,lambda e:self.step(j,x,a,e,w),step))
                smaller=intro_exists(self.run(u,j,x,a),[(s,ls),(t,lt)],pack(sz,tz,tr,sx,ta))
                return intro_exists(goal,[(x,lx),(a,la)],pair(smaller,st))
            return wrap_ex(inst(old,j,at(D.gt,j)),[x,a,v,w],last)
        return gen(j,intro(lj.f,intro_all([(q,B) for q in (u,y,z)],intro(p.f,wrap_ex(p,[s,t],got)))))


def rename_all(p,x):
    return gen(x,at(p,x))


def fstep(x,a,y,z):
    b=V(108)
    return Bex(b,two,AND(EQ(y,digit(x,b)),push(a,b,z)))


def lt1(x,lt):
    return with_le(pa(5,x),lambda pos:absurd(lt,use(pa(7,x),pos),EQ(x,Z)),flip)


def binary(b,lb,fn):
    return cases(use(at(D.last,b,O),lb),fn(Z,lt1(b,hyp(LT(b,O)))),fn(O,hyp(EQ(b,O))))


def half_small(x,b,y,q,e,l):
    # y = 2x+b < 2q
    neg=hyp(LE(q,x))
    bad=le_le(plus_bounds(neg,neg),right(flip(e),D.in_sum(twice(x),b)))
    return prove_by_contra(neg.f,l,bad)


def lt_select(a,b,la,lb):
    t=select(a,b)
    high=D.under(B,t,bpos,b,a,la,refl(t))[1]
    ge=D.times_l(bpos,D.discard(b,two,lb))
    return H(P.identity_eq(mul(B,two),twice(B)),lt_le(high,ge))


def over_clock(stmt,base,advance):
    """Induct using the supplied table of doublings. stmt never needs a power function."""
    j,q,p,q2=vs(90,4)
    def I(k):
        return IF(LT(k,suc(L)),Ball(q,suc(Q),IF(read(T,k,q),stmt(k,q))))
    def close(k,s):
        return intro(LT(k,suc(L)),intro_all([(q,suc(Q))],intro(read(T,k,q),s)))
    lq=hyp(LT(q,suc(Q)))
    eq=same(T,wt,Z,at(D.zgt,h),O,room(big),q,within(lq),tb,hyp(read(T,Z,q)))
    initial=close(Z,rw(eq,lambda a:stmt(Z,a),base()))
    lj=use(at(D.pred,j,L),hyp(LT(suc(j),suc(L))))
    def step(lp,lq2,rs):
        r,r2,d=split(rs,3)
        qa=same(T,wt,suc(j),oneup(j,lj),q2,within(lq2),q,within(lq),r2,hyp(read(T,suc(j),q)))
        old=use(inst(use(hyp(I(j)),lt_trans(lj,at(D.gt,L))),p,lp),r)
        new=advance(j,p,lj,lp,old)
        return rw(trans(flip(d),qa),lambda a:stmt(suc(j),a),new)
    nxt=close(suc(j),wrap_ex(inst(tick,j,lj),[p,q2],step))
    proof=induction(j,I(j),initial,nxt)
    return use(inst(use(at(proof,L),at(D.gt,L)),Q,at(D.gt,Q)),top)


def pairing():
    global F,tot,sep
    F=History(fstep,100)
    i,j,z=vs(94,3)
    tot=hyp(Ball(i,twice(B),Bex(z,B,R(i,z))))
    sep=hyp(every([(i,twice(B)),(j,twice(B)),(z,B)],chain(R(i,z),R(j,z),EQ(i,j))))
    u,y,z,x,b,a=vs(130,6)
    lu,ly=[hyp(LT(t,B)) for t in (u,y)]
    def goal(t):
        return Bex(z,B,F.run(u,t,y,z))
    def stmt(t,q):
        return every([(u,B),(y,B)],IF(LT(y,q),goal(t)))
    def close(q,ans):
        return intro_all([(u,B),(y,B)],intro(LT(y,q),ans))
    def base():
        init=proj(inst(F.zero,u,lu),0)
        e=lt1(y,hyp(LT(y,O)))
        return close(O,give(goal(Z),u,lu,rw(flip(e),lambda w:F.run(u,Z,w,u),init)))
    def advance(j,p,lj,lp,old):
        def fn(lb,e):
            lx=half_bound(y,x,b,ly,lb,e)
            xp=half_small(x,b,y,p,e,hyp(LT(y,twice(p))))
            def pred(la,prior):
                def chosen(lz,k):
                    step=give(fstep(x,a,y,z),b,lb,pair(e,k))
                    nex=many(use(at(F.more,j),lower(j,lj)),(u,lu),(x,lx),(a,la),(y,ly),(z,lz))
                    return give(goal(suc(j)),z,lz,apply(nex,prior,step))
                return get(inst(tot,select(a,b),lt_select(a,b,la,lb)),z,chosen)
            return get(use(many(old,(u,lu),(x,lx)),xp),a,pred)
        return close(twice(p),split_last(y,x,b,fn))
    return over_clock(stmt,base,advance)


def injective():
    j,u,y,v,w,z,x,a,s,c,b,d=vs(130,12)
    args=[(k,B) for k in (u,y,v,w,z)]
    lu,ly,lv,lw,lz=[hyp(LT(k,B)) for k,_ in args]
    def rs(t):
        return F.run(u,t,y,z),F.run(v,t,w,z)
    def I(t):
        return IF(LT(t,suc(L)),every(args,chain(*rs(t),AND(EQ(u,v),EQ(y,w)))))
    def close(t,proof):
        return intro(LT(t,suc(L)),intro_all(args,intros(rs(t),proof)))
    def initial(k,lk,o,lo):
        inv=proj(inst(F.zero,k,lk),1)
        return split(use(many(inv,(o,lo),(z,lz)),hyp(F.run(k,Z,o,z))))
    e1,e2=initial(u,lu,y,ly)
    e3,e4=initial(v,lv,w,lw)
    base=close(Z,pair(trans(flip(e2),e4),trans(e1,flip(e3))))
    lj=use(at(D.pred,j,L),hyp(LT(suc(j),suc(L))))
    def prev(k,lk,o,lo):
        return use(many(use(at(F.less,j),lower(j,lj)),(k,lk),(o,lo),(z,lz)),hyp(F.run(k,suc(j),o,z)))
    def first(lx,la,data1):
        p1,st1=split(data1)
        def second(ls,lc,data2):
            p2,st2=split(data2)
            def bit1(lb,info1):
                e,h1=split(info1)
                def bit2(ld,info2):
                    f,h2=split(info2)
                    ab,cd=select(a,b),select(c,d)
                    eq=apply(many(sep,(ab,lt_select(a,b,la,lb)),(cd,lt_select(c,d,lc,ld)),(z,lz)),h1,h2)
                    bit=D.compare(bpos,b,d,*D.under(B,ab,bpos,b,a,la,refl(ab)),
                                        *D.under(B,ab,bpos,d,c,lc,eq))
                    ac=cancel_left(trans(eq,lift(flip(bit),lambda i:add(mul(B,i),c))),a,c)
                    old=many(use(hyp(I(j)),lt_trans(lj,at(D.gt,L))),(u,lu),(x,lx),(v,lv),(s,ls),(a,la))
                    uv,xs=split(apply(old,p1,rw(flip(ac),lambda k:F.run(v,j,s,k),p2)))
                    return pair(uv,combine(e,lift(xs,lambda i:digit(i,b)),lift(bit,lambda i:digit(s,i)),flip(f)))
                return get(st2,d,bit2)
            return get(st1,b,bit1)
        return wrap_ex(prev(v,lv,w,lw),[s,c],second)
    step=close(suc(j),wrap_ex(prev(u,lu,y,ly),[x,a],first))
    return use(at(induction(j,I(j),base,step),L),at(D.gt,L))


def code(l,r,c):
    return F.run(l,L,r,c)


def branch(x,a,y,c,b):
    s=V(158)
    return AND(EQ(y,digit(x,b)),Bex(s,B,code(a,s,c) if b==Z else code(s,a,c)))


def gstep(x,a,y,z):
    return OR(branch(x,a,y,z,Z),branch(x,a,y,z,O))


def acc(j,y,z):
    return G.run(Z,j,y,z)


def target(y):
    return -acc(L,y,y)


def ibit(b):
    return at(D.zgt,O) if b==Z else at(D.gt,O)


def iff(a,b):
    return AND(IF(a,b),IF(b,a))


def access(bit):
    # For any witness coding (l,r), the last digit selects which child to read next.
    j,l,r,c,x,y,v,a,s=vs(160,9)
    args=[(j,h),(l,B),(r,B),(c,B),(x,B),(y,B)]
    lj,ll,lr,lc,lx,ly=[hyp(LT(k,b)) for k,b in args]
    pair0=hyp(code(l,r,c))
    eq=hyp(EQ(y,digit(x,bit)))
    node,ln,other,lo=(l,ll,r,lr) if bit==Z else (r,lr,l,ll)
    child=hyp(acc(j,x,node))
    full=hyp(acc(suc(j),y,c))
    st=branch(x,node,y,c,bit)
    fst=pair(eq,give(-W.expr[-st][2],other,lo,pair0))
    edge=ors(fst,branch(x,node,y,c,O if bit==Z else Z),bit==Z)
    fwd=apply(many(use(at(G.more,j),lj),(Z,bpos),(x,lx),(node,ln),(y,ly),(c,lc)),child,edge)
    def pred(lv,la,recs):
        pr,step=split(recs)
        def by(k):
            e,sc=split(hyp(branch(v,a,y,c,k)))
            vx,kb=unique_digit(y,v,k,x,bit,ibit(k),ibit(bit),e,eq)
            if k!=bit:
                return absurd(D.L(kb if k==Z else flip(kb),pa(6)),pa(15,O),child.f)
            def aux(ls,rec):
                orig=[(a,la),(s,ls)] if bit==Z else [(s,ls),(a,la)]
                det=many(unique,*orig,(l,ll),(r,lr),(c,lc))
                an=proj(apply(det,rec,pair0),0 if bit==Z else 1)
                return rw(an,lambda t:acc(j,x,t),rw(vx,lambda t:acc(j,t,a),pr))
            return get(sc,s,aux)
        return cases(step,by(Z),by(O))
    back=wrap_ex(use(many(use(at(G.less,j),lj),(Z,bpos),(y,ly),(c,lc)),full),[v,a],pred)
    return intro_all(args,intros([pair0.f,eq.f],pair(intro(full.f,back),intro(child.f,fwd))))


def start():
    global G,unique,exists,lookup
    exists=pairing()
    unique=injective()
    G=History(gstep,150)
    lookup={bit:access(bit) for bit in (Z,O)}


def place(p,q,x):
    return add(p,mul(q,x))


def represented(j,q,d,p,c):
    x=V(171)
    pos=place(p,d,x)
    return Ball(x,B,chain(LT(x,q),LT(pos,B),iff(acc(j,x,c),target(pos))))


def possible(j,q,d,p):
    c=V(172)
    return Bex(c,B,represented(j,q,d,p,c))


def represent(j,q):
    p,d=V(170),V(173)
    return AND(LT(Z,q),Ball(d,suc(Q),IF(LE(mul(q,d),Q),Ball(p,B,possible(j,q,d,p)))))


def all_codes():
    p,y,c,d=vs(170,4)
    l,r,x,b=vs(174,4)
    lp,ly=hyp(LT(p,B)),hyp(LT(y,B))
    def finished(q,pos,res):
        return pair(pos,intro_all([(d,suc(Q))],intro(LE(mul(q,d),Q),intro_all([(p,B)],res))))
    def rep(q,d,p,res):
        return intro_all([(y,B)],intros([LT(y,q),LT(place(p,d,y),B)],res))
    def base():
        yp=lt1(y,hyp(LT(y,O)))
        e=combine(lift(yp,lambda f:place(p,d,f)),P.identity_eq(place(p,d,Z),p))
        def yes(pos):
            initial=proj(inst(G.zero,Z,bpos),0)
            full=rw(flip(yp),lambda i:acc(Z,i,Z),initial)
            t=rw(flip(e),target,pos)
            info=pair(intro(full.f,t),intro(t.f,full))
            return give(possible(Z,O,d,p),Z,bpos,rep(O,d,p,info))
        def no(neg):
            full=hyp(acc(Z,y,O))
            inv=proj(inst(G.zero,Z,bpos),1)
            bad=proj(use(many(inv,(y,ly),(O,big)),full),1)
            t=rw(flip(e),lambda i:-target(i),neg)
            info=pair(intro(full.f,absurd(H(bad,pa(6)),pa(15,Z),-t.f)),
                      intro(-t.f,absurd(hyp(-t.f),t,full.f)))
            return give(possible(Z,O,d,p),O,big,rep(O,d,p,info))
        return finished(O,pa(6),decide(target(p),yes,no))
    def advance(j,q,lj,lq,old):
        posq,old0=split(old)
        dd=twice(d)
        qdd=mul(q,dd)
        large=mul(twice(q),d)
        fit=left(P.identity_eq(large,qdd),hyp(LE(large,Q)))
        ld=D.bounded_succ(le_le(D.factor(posq,dd),fit))
        old=use(inst(old0,dd,ld),fit)
        pq=add(p,d)
        def outside(ng):
            pos=place(pq,dd,y)
            small=le_lt(D.in_sum(pq,mul(dd,y)),hyp(LT(pos,B)))
            info=absurd(small,ng,iff(acc(j,y,Z),target(pos)))
            return give(possible(j,q,dd,pq),Z,bpos,rep(q,dd,pq,info))
        second=decide(LT(pq,B),lambda a:inst(old,pq,a),outside)
        def both(ll,repL):
            def right(lr,repR):
                def join(lc,pair0):
                    pos=place(p,d,y)
                    def div(lb,e):
                        lx=half_bound(y,x,b,ly,lb,e)
                        xq=half_small(x,b,y,q,e,hyp(LT(y,twice(q))))
                        def branch0(bit,eb):
                            eq=trans(e,lift(eb,lambda i:digit(x,i)))
                            t,sub=(p,repL) if bit==Z else (pq,repR)
                            nxt=place(t,dd,x)
                            bridge=combine(lift(eq,lambda i:place(p,d,i)),
                                  P.identity_eq(place(p,d,digit(x,bit)),nxt))
                            lpos=D.L(bridge,hyp(LT(pos,B)))
                            sub0=apply(inst(sub,x,lx),xq,lpos)
                            ab,ba=split(apply(many(lookup[bit],(j,lower(j,lj)),(l,ll),(r,lr),
                                                (c,lc),(x,lx),(y,ly)),pair0,eq))
                            ac=hyp(acc(suc(j),y,c))
                            t0=hyp(target(pos))
                            fw=rw(flip(bridge),target,use(proj(sub0,0),use(ab,ac)))
                            bk=use(ba,use(proj(sub0,1),rw(bridge,target,t0)))
                            return pair(intro(ac.f,fw),intro(t0.f,bk))
                        return binary(b,lb,branch0)
                    info=rep(twice(q),d,p,split_last(y,x,b,div))
                    return give(possible(suc(j),twice(q),d,p),c,lc,info)
                return get(use(many(exists,(l,ll),(r,lr)),lt_le(lr,small)),c,join)
            return get(second,r,right)
        return finished(twice(q),twice_pos(posq),get(inst(old,p,lp),l,both))
    return over_clock(represent,base,advance)


def diagonal():
    c=V(180)
    def impossible(lc,info):
        e=P.identity_eq(place(Z,O,c),c)
        fw,bk=split(apply(inst(info,c,lc),lt_le(lc,small),D.L(flip(e),lc)))
        pos=hyp(acc(L,c,c))
        neg=rw(e,target,use(fw,pos))
        never=prove_by_contra(pos.f,pos,neg)
        yes=use(bk,rw(flip(e),target,never))
        return absurd(yes,never,-sep.f)
    witness=use(inst(proj(all_codes(),1),O,le_lt(weak_lt(big),D.bounded_succ(small))),same_le(pa(10,Q)))
    collision=get(inst(witness,Z,bpos),c,impossible)
    return prove_by_contra(sep.f,hyp(sep.f),collision)


def assumptions():
    return [*frame,qroom.f,ht.f,wt.f,tb.f,top.f,tick.f]


def params():
    return [h,A0,U,M,Q,L,T]


def collision():
    x,y,z=vs(94,3)
    lx,ly,lz=[hyp(LT(u,b)) for u,b in [(x,twice(B)),(y,twice(B)),(z,B)]]
    wanted=amp.collision(twice(B),B)
    rx,ry,ne=hyp(R(x,z)),hyp(R(y,z)),hyp(-EQ(x,y))
    clash=intro_exists(wanted,[(x,lx),(y,ly),(z,lz)],pack(rx,ry,ne))
    same=prove_by_contra(ne.f,clash,hyp(-wanted))
    no=intro_all([(x,twice(B)),(y,twice(B)),(z,B)],intros([rx.f,ry.f],same))
    assert no.f==sep.f
    hit=prove_by_contra(-wanted,no,diagonal())
    std=hyp(amp.total(twice(B),B))
    total0=intro_all([(x,twice(B))],get(inst(std,x,lx),V(182),
           lambda l,t:give(Bex(z,B,R(x,z)),V(182),l,t)))
    return intro(std.f,cut(total0,hit))


def main():
    out=Path('certs/narrow/tiny.lk')
    out.parent.mkdir(exist_ok=True,parents=True)
    setup_tiny(out)
    start()
    th=collision()
    W.finish(gens([*params(),B],intros([*assumptions(),big.f,small.f],th)))


if __name__=='__main__': main()

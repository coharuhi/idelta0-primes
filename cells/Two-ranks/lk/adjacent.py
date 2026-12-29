"""An ordinary LK proof generator for the two-base chart.
Run in the upstream lk directory with PYTHONPATH=$PWD:$PWD/proof/capacity.
"""
import sys
import smooth as Y
Y.init(sys.argv[1])
from base import *
from functools import cache
W.subst_lemma=cache(W.subst_lemma)
P.init()
dy=Y.dy
one=Y.dy_one()
dbl=Y.dy_double()
half=Y.dy_half()
times=Y.dy_product(dbl,half)
def together(t,x,y):
    if t.f!=x:raise AssertionError((show(t.f,6),show(x,6),y))
    return t
def step(name,t):
    global end
    end=checkpoint(name,t)
    if len(sys.argv)>2 and name==sys.argv[2]:
        W.finish(t)
        sys.exit(0)
    return t
def hs(*fs):return list(map(hyp,fs))
def get1(p,fn):
    t=fresh()
    return get(p,t,lambda lt,v:fn(t,lt,v))
def oneup(n):return at(D.zgt,n)
def fix(p,f):
    return rw(norm(D.data(p)[0],f),dy,p)
def pos(d):return proj(d,0)
def twiceD(d):return law(dbl,D.data(pos(d))[1],d)
def halfD(t,d):return law(half,t,d)
def prodD(d,e):return law(times,D.data(pos(d))[1],d,D.data(pos(e))[1],e)
def dycase(x,h,unit,big):
    def larger(g):
        def read(u,_,e):
            du=halfD(u,rw(flip(e),dy,h))
            return big(u,du,e,H(e,add_pos_left(u,pos(du))))
        return get1(Y.is_even(h,g),read)
    return with_le(le1(pos(h)),larger,unit)

def dyind(t,prop,basis,next0):
    def step0(ih):
        dt=hyp(dy(t))
        def two0(u,du,e,lt):
            mid=next0(u,du,use(ih(u,lt),du))
            together(mid,prop(twice(u)),'step')
            return rw(e,prop,mid)
        return intro(dt.f,dycase(t,dt,lambda e:rw(e,prop,basis),two0))
    return strong(t,lambda x:IF(dy(x),prop(x)),step0)
def quotient(x,y):
    z=V(2110)
    return Bex(z,suc(y),AND(dy(z),EQ(y,mul(x,z))))

def divisibility():
    x,y,M=variables(3)
    def prop(t):
        return Ball(y,suc(M),chain(dy(y),LE(t,y),quotient(t,y)))
    ly,dy0=hs(LT(y,suc(M)),dy(y))
    ans=give(quotient(O,y),y,succ_lt(y),pair(dy0,flip(one_l(y))))
    first=intro_all([(y,suc(M))],intros([dy0.f,LE(O,y)],ans))
    def advance(u,du,prior):
        hh=hyp(LE(twice(u),y))
        big=lt_le(le_lt(le1(pos(du)),add_pos_left(u,pos(du))),hh)
        def pair_y(v,lv,ev):
            dv=halfD(v,rw(flip(ev),dy,dy0))
            uv=Y.halve_le(right(flip(ev),hh))
            now=law(prior,v,lt_le(lv,D.add_r(last(ly),O)),dv,uv)
            def got(z,lz,t):
                dz,eq=split(t)
                et=combine(flip(ev),lift(eq,twice),flip(distribute_right(u,u,z)))
                return give(quotient(twice(u),y),z,lt_le(lz,D.add_r(last(lv),O)),pair(dz,et))
            return get1(now,got)
        return intro_all([(y,suc(M))],intros([dy0.f,hh.f],get1(Y.is_even(dy0,big),pair_y)))
    result=gen(M,dyind(x,prop,first,advance))
    y=fresh()
    dx,dy0,lo=hs(dy(x),dy(y),LE(x,y))
    return close([x,y],[dx,dy0,lo],law(result,y,x,dx,y,succ_lt(y),dy0,lo))
divides=step('divides',divisibility())
def by_div(dx,dy0,lo,fn):
    x,y=D.data(pos(dx))[1],D.data(pos(dy0))[1]
    return get1(law(divides,x,y,dx,dy0,lo),lambda z,lz,r:fn(z,*split(r)))

def linear(B,z,l):return EQ(add(z,l),add(O,mul(B,l)))
def tag(B,z):
    l=Y.l
    return Bex(l,suc(z),linear(B,z,l))
def mark(B,z):return AND(dy(z),tag(B,z))
def mark1(B):return at(gen(Y.q,Y.mark_one()),B)
def up_mark():
    B,x=Y.q,Y.z
    big,d,m=hs(above(B),dy(B),mark(B,x))
    return close([B,x],[big,d,m],Y.advance(times,big,d,m))
up=step('up',up_mark())
def lower_mark():
    B,u=variables(2)
    big,d,m,g=hs(above(B),dy(B),mark(B,u),above(u))
    pu=pos(proj(m,0))
    def read(l,ll,e):
        def zero(z):
            one0=rw(flip(z),lambda w:linear(B,u,w),e)
            eq=combine(flip(pa(1,u)),one0,lift(pa(9,B),lambda t:add(O,t)),pa(1,O))
            return reject(H(eq,g),LE(B,u))
        def more(pl):
            # B + l <= B*l + 1 via l=1+t and t <= B*t.
            def difference(t,_,f):
                w=lift(f,lambda x:mul(B,x))
                return derive(B,u,same_le(flip(e)),same_le(flip(w)),same_le(f),D.factor(pos(d),t))
            return gap_value(le1(pl),difference)
        return caseZero(l,zero,more)
    return close([B,u],[big,d,m,g],get1(proj(m,1),read))
low=step('low',lower_mark())
def strip_mark():
    B,u=variables(2)
    z=mul(B,u)
    big,d,du,m=hs(above(B),dy(B),dy(u),mark(B,z))
    def read(l,ll,e):
        # z+l=1+Bl, so if l<u, B*u>=B*l+B>1+B*l.
        bad=hyp(LT(l,u))
        lt0=H(flip(D.succmul(B,l)),L(pa(3,mul(B,l),O),D.add_l(mul(B,l),big)))
        err=lt_le(lt0,le_le(D.times_l(pos(d),disc(bad)),right(e,D.in_sum(z,l))))
        bound=prove_by_contra(bad.f,err,same(add(O,mul(B,l))))
        def difference(t,_,f):
            et=lift(f,lambda v:mul(B,v))
            # t+u=l<=z gives t<=u only after cancellation.
            eq=balance(add(u,t),add(O,mul(B,t)),flip(f),e,et)
            # If u<t then Bt>=2t contradicts u+t=1+Bt.
            extra=hyp(LT(u,t))
            def nz(pt):
                cap=left(Y.prod2(t),D.times_r(disc(big),pt))
                return lt_le(add_lt(extra,t),le_le(cap,right(flip(eq),right(pa(3,mul(B,t),O),D.in_sum(mul(B,t),O)))))
            small=prove_by_contra(extra.f,nz(le_lt(pa(5,u),extra)),same(add(u,t)))
            return give(tag(B,u),t,under(small),eq)
        return gap_value(bound,difference)
    return close([B,u],[big,d,du,m],pair(du,get1(proj(m,1),read)))
strip=step('strip',strip_mark())

def aligned(B,v,U):return AND(mark(B,U),mark(twice(B),mul(U,v)))
def chart(B,v,U):
    j=V(2111)
    return AND(aligned(B,v,U),Ball(j,U,-aligned(B,v,j)))
def first_chart():
    B=fresh()
    first=mark1(B)
    other=rw(flip(pa(10,O)),lambda z:mark(twice(B),z),mark1(twice(B)))
    j=V(2111)
    new=hyp(aligned(B,O,j))
    bad=hyp(LT(j,O))
    no=prove_by_contra(new.f,bad,le1(pos(proj(proj(new,0),0))))
    return gen(B,pair(pair(first,other),intro_all([(j,O)],no)))
initial=step('initial',first_chart())
def cp(c):return pos(proj(proj(proj(c,0),0),0))
def tag_of(c):return proj(proj(proj(c,0),0),1)
def unique_chart():
    B,v,u,w=variables(4)
    cu,cw=hs(chart(B,v,u),chart(B,v,w))
    def comp(a,b,x,y):
        lt=hyp(LT(a,b))
        return prove_by_contra(lt.f,proj(x,0),inst(proj(y,1),a,lt))
    return close([B,v,u,w],[cu,cw],D.anti(comp(w,u,cw,cu),comp(u,w,cu,cw)))
unique=step('unique',unique_chart())

def dlarge(db):
    B=D.data(pos(db))[1]
    return le_lt(le1(pos(db)),add_pos_left(B,pos(db)))
def align_up(B,v,u,big,db,a):
    h,g=split(a)
    new=law(up,B,u,big,db,h)
    old=law(up,twice(B),mul(u,v),dlarge(db),twiceD(db),g)
    eq=norm(mul(twice(B),mul(u,v)),mul(mul(B,u),twice(v)))
    return pair(new,rw(eq,lambda z:mark(twice(B),z),old))

def align_down(B,v,w,big,db,dv,cap,a,fn):
    # w aligns with 2v <= B. Its first factor is divisible by B.
    h,g=split(a)
    dw=proj(h,0)
    def unit(eq):
        mark0=rw(combine(lift(flip(eq),lambda z:mul(z,twice(v))),one_l(twice(v))),
                 lambda z:mark(twice(B),z),g)
        bad=law(low,twice(B),twice(v),dlarge(db),twiceD(db),mark0,dlarge(dv))
        return le_lt(cap,add_pos_left(B,pos(db))),bad
    large=with_le(le1(pos(dw)),lambda a:a,lambda e:absurd(*unit(e),above(w)))
    le=law(low,B,w,big,db,h,large)
    def prior(t,dt,e):
        ht=law(strip,B,t,big,db,dt,rw(e,lambda k:mark(B,k),h))
        eq=combine(lift(e,lambda z:mul(z,twice(v))),norm(mul(mul(B,t),twice(v)),mul(twice(B),mul(t,v))))
        gt=law(strip,twice(B),mul(t,v),dlarge(db),twiceD(db),prodD(dt,dv),
               rw(eq,lambda z:mark(twice(B),z),g))
        return fn(t,e,pair(ht,gt))
    return by_div(db,dw,le,prior)
def chart_up():
    B,v,u=variables(3)
    big,db,dv,cap,c=hs(above(B),dy(B),dy(v),LE(twice(v),B),chart(B,v,u))
    new=align_up(B,v,u,big,db,proj(c,0))
    j=V(2111)
    a,lj=hs(aligned(B,twice(v),j),LT(j,mul(B,u)))
    # Discharge the proposed competitor outside the existential elimination.
    def impossible(t,e,old):
        le=cancel_times(pos(db),weak_lt(L(e,lj)))
        def equal(eq):
            return reject(L(combine(e,lift(eq,lambda v:mul(B,v))),lj),LT(O,O))
        def small(lt):return absurd(old,inst(proj(c,1),t,lt),LT(O,O))
        return with_le(le,small,equal)
    out=align_down(B,v,j,big,db,dv,cap,a,impossible)
    no=prove_by_contra(a.f,out,same(O))
    return close([B,v,u],[big,db,dv,cap,c],pair(new,intro_all([(j,mul(B,u))],no)))
ascend=step('ascend',chart_up())

def chart_down():
    B,v,w=variables(3)
    big,db,dv,cap,c=hs(above(B),dy(B),dy(v),LE(twice(v),B),chart(B,twice(v),w))
    u=fresh()
    target=Bex(u,suc(w),AND(EQ(w,mul(B,u)),chart(B,v,u)))
    def prior(t,e,a):
        j=V(2111)
        gj,lj=hs(aligned(B,v,j),LT(j,t))
        b=align_up(B,v,j,big,db,gj)
        lt=H(flip(e),D.mul_l(pos(db),lj))
        no=prove_by_contra(gj.f,b,inst(proj(c,1),mul(B,j),lt))
        le=right(flip(e),D.factor(pos(db),t))
        return give(target,t,under(le),pair(e,pair(a,intro_all([(j,t)],no))))
    return close([B,v,w],[big,db,dv,cap,c],align_down(B,v,w,big,db,dv,cap,proj(c,0),prior))
descend=step('descend',chart_down())

def below(B,D0,v):
    i=V(2112)
    return Bex(i,suc(D0),chart(B,v,i))
def below_chart():
    # Descend by halving from B. Induct on the missing dyadic factor.
    B,T,w,v=variables(4)
    big,db,c=hs(above(B),dy(B),chart(B,B,T))
    def prop(t):
        return Ball(v,suc(B),chain(dy(v),EQ(B,mul(t,v)),below(B,T,v)))
    dv,l=hs(dy(v),LT(v,suc(B)))
    def given(t,result):
        return intro_all([(v,suc(B))],intros([dy(v),EQ(B,mul(t,v))],result))
    eq=hyp(EQ(B,mul(O,v)))
    init=rw(trans(eq,one_l(v)),lambda t:chart(B,t,T),c)
    first=given(O,give(below(B,T,v),T,succ_lt(T),init))
    def advance(u,du,prior):
        e=hyp(EQ(B,mul(twice(u),v)))
        e0=trans(e,norm(mul(twice(u),v),mul(u,twice(v))))
        lo=right(flip(e0),D.factor(pos(du),twice(v)))
        prev=law(prior,twice(v),under(lo),twiceD(dv),e0)
        def read(w,lw,sw):
            prior0=law(descend,B,v,w,big,db,dv,lo,sw)
            def got(z,lz,t):
                return give(below(B,T,v),z,lt_le(lz,D.add_r(last(lw),O)),proj(t,1))
            return get1(prior0,got)
        return given(twice(u),get1(prev,read))
    pr=dyind(w,prop,first,advance)
    s=fresh()
    ds,ls=hs(dy(s),LE(s,B))
    def apply0(z,dz,e):
        return law(pr,z,dz,s,under(ls),ds,trans(e,pa(12,s,z)))
    return close([B,T,s],[big,db,c,ds,ls],by_div(ds,db,ls,apply0))
below_all=step('below',below_chart())

def larger(B):
    return lambda v:mul(v,B)
def transfer_chart():
    B,v,u=variables(3)
    big,db=hs(above(B),dy(B))
    b2=twice(B)
    def prop(t):
        return Ball(u,suc(M),chain(LE(t,B),chart(B,t,u),chart(b2,t,mul(t,u))))
    M=fresh()
    def exact(t,result):
        return intro_all([(u,suc(M))],intros([LE(t,B),chart(B,t,u)],result))
    e=law(unique,B,O,O,u,at(initial,B),hyp(chart(B,O,u)))
    first=exact(O,rw(trans(e,flip(one_l(u))),lambda z:chart(b2,O,z),at(initial,b2)))
    def advance(t,dt,ih):
        cap,c,lu=hs(LE(twice(t),B),chart(B,twice(t),u),LT(u,suc(M)))
        def down(w,lw,raw):
            eq,sw=split(raw)
            prev=law(ih,w,lt_le(lw,D.add_r(last(lu),O)),le_le(D.in_sum(t,t),cap),sw)
            high=law(ascend,b2,t,mul(t,w),dlarge(db),twiceD(db),dt,
                     le_le(cap,D.in_sum(B,B)),prev)
            goal=mul(twice(t),u)
            rewrite=combine(norm(mul(b2,mul(t,w)),mul(twice(t),mul(B,w))),
                    lift(flip(eq),lambda z:mul(twice(t),z)))
            return rw(rewrite,lambda z:chart(b2,twice(t),z),high)
        return exact(twice(t),get1(law(descend,B,t,u,big,db,dt,cap,c),down))
    proof=gen(M,dyind(v,prop,first,advance))
    w=fresh()
    c=hyp(chart(B,B,w))
    prev=law(proof,w,B,db,w,succ_lt(w),same(B),c)
    out=law(ascend,b2,B,mul(B,w),dlarge(db),twiceD(db),db,same(b2),prev)
    return close([B,w],[big,db,c],out)
transfer=step('transfer',transfer_chart())

def amount(X):return add(two,X)
def height(X):return twice(amount(X))
def extent(X):return mul(height(X),mul(amount(X),amount(X)))
def frame(X,B,U):return conj(LT(two,B),dy(B),chart(B,B,U),LT(X,U))
def frame_goal(X):
    b,u=vv(2113,2)
    return nest([(b,suc(height(X))),(u,suc(extent(X)))],frame(X,b,u))
def build_frame():
    X=fresh()
    T=amount(X)
    goal=frame_goal(X)
    def test(b):return conj(above(b),dy(b),below(b,T,b))
    twoD=twiceD(one)
    big=succ_lt(O)
    c=law(ascend,two,O,O,big,twoD,one,same(two),at(initial,two))
    c=rw(pa(10,two),lambda z:chart(two,two,z),c)
    ok=under(D.in_sum(two,X))
    basis=pack(big,twoD,give(below(two,T,two),two,ok,c))
    together(basis,test(two),'chart base')
    def maximum(B,lB,facts,high):
        b2=twice(B)
        large,db,have=split(facts,3)
        lt=twice_lt(large)
        db2=twiceD(db)
        le=last(lB)
        upto=plus_bounds(le,le)
        pT=lt_le(twice_pos(pa(6)),D.in_sum(two,X))
        def witness(w,lw,cw):
            W0=mul(b2,mul(B,w))
            hit=law(transfer,B,w,large,db,cw)
            lo=right(pa(12,mul(B,w),b2),D.factor(prod(pos(db),cp(cw)),b2))
            small=hyp(LE(W0,X))
            upper=le_le(small,right(pa(3,X,two),D.in_sum(X,two)))
            test2=pack(dlarge(db),db2,give(below(b2,T,b2),W0,under(upper),hit))
            below_b=high(b2,under(le_le(lo,upper)),test2)
            limit=prove_by_contra(small.f,add_pos_left(B,pos(db)),below_b)
            vol=le_le(D.times_r(le,cp(cw)),D.times_l(pT,last(lw)))
            room=le_le(D.times_r(upto,prod(pos(db),cp(cw))),D.times_l(twice_pos(pT),vol))
            return emit_witness(goal,b2,under(upto),W0,under(room),pack(lt,db2,hit,limit))
        return get1(have,witness)
    return gen(X,extremum(test,suc(T),two,ok,basis,maximum,True))
frames=step('frames',build_frame())

def index(a,U,r):
    l,t=vv(2142,2)
    return nest([(l,suc(U)),(t,suc(U))],
                conj(EQ(U,suc(mul(a,l))),EQ(l,add(mul(a,t),r)),LT(r,a)))
def index_at_one():
    a=fresh()
    p=yes(a)
    out=emit_witness(index(a,O,Z),Z,oneup(O),Z,oneup(O),
                     pack(norm(O,suc(mul(a,Z))),norm(Z,add(mul(a,Z),Z)),p))
    return close([a],[p],out)
idx0=step('idx0',index_at_one())
def cancel_mul(pa,e):
    return D.anti(cancel_times(pa,same_le(e)),cancel_times(pa,same_le(flip(e))))
def unique_index():
    a,U,r,s=variables(4)
    pa0,hr,hs0=hs(positive(a),index(a,U,r),index(a,U,s))
    def f(l,t,ll,lt,info):
        el,et,ra=split(info,3)
        def g(m,w,lm,lw,data):
            em,ew,sa=split(data,3)
            eq=combine(pa(3,O,mul(a,l)),flip(el),em,pa(3,mul(a,m),O))
            both=cancel_mul(pa0,cancel_left(eq,mul(a,l),mul(a,m)))
            lo,hi=D.under(a,l,pa0,t,r,ra,et)
            lo1,hi1=D.under(a,m,pa0,w,s,sa,ew)
            eqtw=D.compare(pa0,t,w,lo,hi,right(flip(both),lo1),L(flip(both),hi1))
            same_sum=combine(flip(et),both,ew,lift(flip(eqtw),lambda v:add(mul(a,v),s)))
            return cancel_left(same_sum,r,s)
        return many_get(hs0,2,g)
    return close([a,U,r,s],[pa0,hr,hs0],many_get(hr,2,f))
idxuniq=step('idxuniq',unique_index())

def index_step():
    a,U,r=variables(3)
    B=suc(a)
    pu,pa0,h,small=hs(positive(U),positive(a),index(a,U,r),LT(suc(r),a))
    def got(l,t,ll,lt,data):
        old,quot,ra=split(data,3)
        # l'=U+l and t'=l+t.
        l1,t1=add(U,l),add(l,t)
        large=left(Y.prod2(U),D.times_r(inc(le1(pa0)),pu))
        lcap=under(le_le(plus_bounds(same(U),last(ll)),large))
        tcap=under(le_le(plus_bounds(last(ll),last(lt)),large))
        eq0=balance(mul(B,U),suc(mul(a,l1)),old)
        eq1=balance(l1,add(mul(a,t1),suc(r)),old,quot)
        return emit_witness(index(a,mul(B,U),suc(r)),l1,lcap,t1,tcap,pack(eq0,eq1,small))
    return close([a,U,r],[pu,pa0,h,small],many_get(h,2,got))
idxnext=step('idxnext',index_step())

def inside(a,t,ga,cap):
    # 1<a, 2t<=a+1 imply t<a.
    bad=hyp(LE(a,t))
    cost=le_le(plus_bounds(bad,bad),cap)
    return prove_by_contra(bad.f,D.add_l(a,ga),cost)
def next_small(a,t,ga,cap,lt):return le_lt(disc(lt),inside(a,t,ga,cap))
def index_exists():
    a,M,v,U=variables(4)
    B=suc(a)
    ga,db=hs(above(a),dy(B))
    pa0=lt_trans(pa(6),ga)
    gb=lt_trans(ga,succ_lt(a))
    def goal(t,U):
        r=V(2117)
        return Bex(r,t,index(a,U,r))
    def prop(t):
        return Ball(U,suc(M),chain(LE(t,B),chart(B,t,U),goal(t,U)))
    def wrap(t,out):
        return intro_all([(U,suc(M))],intros([LE(t,B),chart(B,t,U)],out))
    e=law(unique,B,O,O,U,at(initial,B),hyp(chart(B,O,U)))
    first=wrap(O,give(goal(O,U),Z,pa(6),rw(e,lambda k:index(a,k,Z),law(idx0,a,pa0))))
    def next0(t,dt,ih):
        cap0,hi,lu=hs(LE(twice(t),B),chart(B,twice(t),U),LT(U,suc(M)))
        def down(w,lw,prev):
            eq,sw=split(prev)
            indices=law(ih,w,lt_le(lw,D.add_r(last(lu),O)),le_le(D.in_sum(t,t),cap0),sw)
            def got(r,lr,ix):
                step=law(idxnext,a,w,r,cp(sw),pa0,ix,next_small(a,t,ga,cap0,lr))
                return give(goal(twice(t),U),suc(r),le_lt(disc(lr),add_pos_left(t,pos(dt))),
                            rw(flip(eq),lambda k:index(a,k,suc(r)),step))
            return get1(indices,got)
        return wrap(twice(t),get1(law(descend,B,t,U,gb,db,dt,cap0,hi),down))
    all0=gen(M,dyind(v,prop,first,next0))
    w=fresh()
    dv,small,sw=hs(dy(v),LE(v,B),chart(B,v,w))
    return close([a,v,w],[ga,db,dv,small,sw],law(all0,w,v,dv,w,succ_lt(w),small,sw))
indices=step('indices',index_exists())
def shrink_mark(B,y,big,db,my,gy,fn):
    dy0=proj(my,0)
    le=law(low,B,y,big,db,my,gy)
    def got(w,dw,ey):
        out=law(strip,B,w,big,db,dw,rw(ey,lambda t:mark(B,t),my))
        lt=H(flip(ey),L(one_l(w),D.mul_lt(big,pos(dw))))
        return fn(w,ey,out,lt)
    return by_div(db,dy0,le,got)
def spacing():
    # Consecutive positive marked numbers differ by at least a factor B.
    B,x,y,M=variables(4)
    big,db=hs(above(B),dy(B))
    def prop(u):
        return IF(mark(B,u),Ball(y,suc(M),chain(mark(B,y),LT(u,y),LE(mul(B,u),y))))
    mx,my,lt,ly=hs(mark(B,x),mark(B,y),LT(x,y),LT(y,suc(M)))
    def step0(ih):
        def unit(e):
            r=law(low,B,y,big,db,my,L(flip(e),lt))
            return left(combine(flip(pa(10,B)),lift(e,lambda t:mul(B,t))),r)
        def large(g):
            def down0(u,ex,mu,lx):
                def down1(w,ey,mw,lw):
                    small=L(ex,H(ey,lt))
                    neg=hyp(LE(w,u))
                    order=prove_by_contra(neg.f,small,D.times_l(pos(db),neg))
                    prev=law(ih(u,lx),mu,w,lt_le(under(weak_lt(lw)),D.add_r(last(ly),O)),mw,order)
                    return right(flip(ey),left(lift(flip(ex),lambda t:mul(B,t)),D.times_l(pos(db),prev)))
                return shrink_mark(B,y,big,db,my,lt_trans(g,lt),down1)
            return shrink_mark(B,x,big,db,mx,g,down0)
        out=with_le(le1(pos(proj(mx,0))),large,unit)
        return intro(mx.f,intro_all([(y,suc(M))],intros([my.f,lt.f],out)))
    all0=gen(M,strong(x,prop,step0))
    z=fresh()
    mz,ltz=hs(mark(B,z),LT(x,z))
    return close([B,x,z],[big,db,mx,mz,ltz],law(all0,z,x,mx,z,succ_lt(z),mz,ltz))
separate=step('separate',spacing())

def dy_gap():
    u,v=variables(2)
    du,dv,lt=hs(dy(u),dy(v),LT(u,v))
    def got(w,dw,e):
        def unit(eq):
            same0=combine(e,lift(flip(eq),lambda t:mul(u,t)),pa(10,u))
            return reject(H(same0,lt),LE(twice(u),v))
        def high(g):
            return right(flip(e),left(Y.by2(u),D.times_l(pos(du),disc(g))))
        return with_le(le1(pos(dw)),high,unit)
    return close([u,v],[du,dv,lt],by_div(du,dv,weak_lt(lt),got))
gap2=step('gap2',dy_gap())
def frame0(a,T,m):
    B=suc(a)
    return conj(above(a),dy(B),chart(B,B,T),index(a,T,m))
def segment(a,T,m,d,k):
    B=suc(a)
    u,U,v,V0,i,j=map(V,[2144,2121,2122,2123,2124,3502])
    return nest([(u,suc(B)),(U,suc(d)),(v,B),(V0,suc(T)),(i,u),(j,v)],
            conj(dy(u),dy(v),chart(B,u,U),chart(B,v,V0),index(a,U,i),index(a,V0,j),
                 EQ(d,mul(U,v)),EQ(k,add(mul(m,i),j))))
def start_segment():
    a,T,m=variables(3)
    B=suc(a)
    f=hyp(frame0(a,T,m))
    ga,db,c,ix=split(f,4)
    pa0=lt_trans(pa(6),ga)
    gb=lt_trans(ga,succ_lt(a))
    h=at(initial,B)
    z=law(idx0,a,pa0)
    out=emit_witness(segment(a,T,m,O,Z),O,lt_trans(gb,succ_lt(B)),O,succ_lt(O),
                      O,gb,O,under(le1(cp(c))),Z,pa(6),Z,pa(6),
                      pack(one,one,h,h,z,z,flip(pa(10,O)),norm(Z,add(mul(m,Z),Z))))
    return close([a,T,m],[f],out)
startseg=step('startseg',start_segment())

def advance_segment():
    a,T,m,d,k=variables(5)
    B=suc(a)
    f,small,p=hs(frame0(a,T,m),LT(d,T),segment(a,T,m,d,k))
    ga,db,c,ix=split(f,4)
    pa0=lt_trans(pa(6),ga)
    gb=lt_trans(ga,succ_lt(a))
    goal=segment(a,T,m,twice(d),suc(k))
    def read(u,U,v,Q,i,j,lu,lU,lv,lQ,li,lj,body):
        du,dv,cu,cv,iu,iv,ed,ek=split(body,8)
        pd=lt_le(cp(cu),last(lU))
        keepU=lt_le(lU,inc(D.in_sum(d,d)))
        cap=law(gap2,v,B,dv,db,lv)
        nc=law(ascend,B,v,Q,gb,db,dv,cap,cv)
        nq=law(idxnext,a,Q,j,cp(cv),pa0,iv,next_small(a,v,ga,cap,lj))
        def keep(twov):
            def bound(w,lw,sw):
                eq=law(unique,B,twice(v),mul(B,Q),w,nc,sw)
                return L(flip(eq),lw)
            size=get1(law(below_all,B,T,twice(v),gb,db,c,twiceD(dv),cap),bound)
            hp=combine(lift(ed,twice),flip(pa(14,U,v,v)))
            hk=combine(lift(ek,suc),pa(2,mul(m,i),j,O))
            return emit_witness(goal,u,lu,U,keepU,twice(v),twov,mul(B,Q),size,i,li,
                                suc(j),le_lt(disc(lj),add_pos_left(v,pos(dv))),
                                pack(du,twiceD(dv),cu,nc,iu,nq,hp,hk))
        def wrap(eq):
            def high(e):
                raw=rw(e,lambda v:chart(B,v,U),cu)
                et=law(unique,B,B,T,U,c,raw)
                return absurd(H(et,small),last(lU),LT(u,B))
            lt=with_le(last(lu),lambda h:h,high)
            capu=law(gap2,u,B,du,db,lt)
            new=law(ascend,B,u,U,gb,db,du,capu,cu)
            nu=law(idxnext,a,U,i,cp(cu),pa0,iu,next_small(a,u,ga,capu,li))
            tq=law(unique,B,B,mul(B,Q),T,rw(eq,lambda v:chart(B,v,mul(B,Q)),nc),c)
            jm=law(idxuniq,a,T,suc(j),m,pa0,rw(tq,lambda v:index(a,v,suc(j)),nq),ix)
            dh=combine(lift(ed,twice),flip(pa(14,U,v,v)),lift(eq,lambda z:mul(U,z)),pa(12,U,B))
            kh=combine(lift(ek,suc),pa(2,mul(m,i),j,O),lift(jm,lambda t:add(mul(m,i),t)),
                       flip(D.succmul(m,i)),flip(pa(1,mul(m,suc(i)))))
            return emit_witness(goal,twice(u),under(capu),mul(B,U),under(same_le(flip(dh))),
                                O,gb,O,under(le1(cp(c))),suc(i),le_lt(disc(li),add_pos_left(u,pos(du))),
                                Z,pa(6),pack(twiceD(du),one,new,at(initial,B),nu,law(idx0,a,pa0),
                                          trans(dh,flip(pa(10,mul(B,U)))),kh))
        return with_le(cap,keep,wrap)
    return close([a,T,m,d,k],[f,small,p],many_get(p,6,read))
nextseg=step('nextseg',advance_segment())

def single_segment():
    a,T,m,d,k,r=variables(6)
    B=suc(a)
    f,p,t=hs(frame0(a,T,m),segment(a,T,m,d,k),segment(a,T,m,d,r))
    ga,db,c,ix=split(f,4)
    pa0=lt_trans(pa(6),ga)
    gb=lt_trans(ga,succ_lt(a))
    def read(u,U,v,Q,i,j,lu,lU,lv,lQ,li,lj,body):
        du,dv,cu,cv,iu,iv,ed,ek=split(body,8)
        def other(x,A,y,C,h,l,lx,lA,ly,lC,lh,ll,raw):
            dx,dy0,cx,cy,ix0,iy,ed0,er=split(raw,8)
            def compare(U,A,cu,cx,lv,v,ed,lA):
                neg=hyp(LT(U,A))
                cap=law(separate,B,U,A,gb,db,proj(proj(cu,0),0),proj(proj(cx,0),0),neg)
                err=lt_le(L(flip(ed),D.mul_l(cp(cu),lv)),le_le(left(pa(12,B,U),cap),last(lA)))
                return prove_by_contra(neg.f,err,same(d))
            ea=D.anti(compare(A,U,cx,cu,ly,y,ed0,lU),compare(U,A,cu,cx,lv,v,ed,lA))
            ev=cancel_mul(cp(cu),combine(flip(ed),ed0,lift(flip(ea),lambda z:mul(z,y))))
            eq=law(unique,B,y,Q,C,rw(ev,lambda z:chart(B,z,Q),cv),cy)
            eh=law(idxuniq,a,A,i,h,pa0,rw(ea,lambda z:index(a,z,i),iu),ix0)
            el=law(idxuniq,a,C,j,l,pa0,rw(eq,lambda z:index(a,z,j),iv),iy)
            return combine(ek,lift(eh,lambda z:add(mul(m,z),j)),
                           lift(el,lambda z:add(mul(m,h),z)),flip(er))
        return many_get(t,6,other)
    return close([a,T,m,d,k,r],[f,p,t],many_get(p,6,read))
singleseg=step('singleseg',single_segment())
def compare_segments():
    # A shared index for any two frames. No induction on an unbounded claim.
    a,T,m,b,S,n,d=variables(7)
    f,g=hs(frame0(a,T,m),frame0(b,S,n))
    def common0(z):
        k=V(2126)
        return Bex(k,z,AND(segment(a,T,m,z,k),segment(b,S,n,z,k)))
    def wrap(z,res):return intros([LT(z,T),LT(z,S)],res)
    def prop(z):return chain(LT(z,T),LT(z,S),common0(z))
    z0=pair(law(startseg,a,T,m,f),law(startseg,b,S,n,g))
    init=wrap(O,give(common0(O),Z,pa(6),z0))
    def advance(x,dx,ih):
        more=add_pos_left(x,pos(dx))
        left0=lt_trans(more,hyp(LT(twice(x),T)))
        right0=lt_trans(more,hyp(LT(twice(x),S)))
        def got(k,lk,data):
            h,i=split(data)
            X=law(nextseg,a,T,m,x,k,f,left0,h)
            Y0=law(nextseg,b,S,n,x,k,g,right0,i)
            return give(common0(twice(x)),suc(k),le_lt(disc(lk),more),pair(X,Y0))
        return wrap(twice(x),get1(apply(ih,left0,right0),got))
    return close([a,T,m,b,S,n],[f,g],dyind(d,prop,init,advance))
shared=step('shared',compare_segments())

def scope(X):
    a,T,m=vv(1261,3)
    return [(a,height(X)),(T,suc(extent(X))),(m,suc(a))]
def available(X):
    a,T,m=vv(1261,3)
    return nest(scope(X),AND(LT(X,T),frame0(a,T,m)))
def have_frame():
    import arithmetic
    X=fresh()
    def got(B,T,lB,lT,info):
        high,db,c,low=split(info,4)
        def pred(a,_,ee):
            eq=combine(ee,pa(3,O,a))
            ga=arithmetic.predlt(O,a,H(eq,high))
            ds=rw(eq,dy,db)
            ct=rw(eq,lambda v:chart(v,v,T),c)
            la=lt_le(succ_lt(a),left(eq,last(lB)))
            def getm(m,lm,ix):
                return emit_witness(available(X),a,la,T,lT,m,lm,pair(low,pack(ga,ds,ct,ix)))
            return get1(law(indices,a,suc(a),T,ga,ds,ds,same(suc(a)),ct),getm)
        return gap_value(le1(pos(db)),pred)
    return gen(X,many_get(at(frames,X),2,got))
exists_frame=step('exists_frame',have_frame())
def log_graph(X,k):
    d,a,T,m=vv(1260,4)
    return nest([(d,suc(X)),*scope(X)],
                conj(dy(d),LT(X,twice(d)),LT(X,T),frame0(a,T,m),segment(a,T,m,d,k)))
def intro_log(X,k,d,a,T,m,low,la,lT,lm,dd,high,small,fr,seg):
    return emit_witness(log_graph(X,k),d,under(low),a,la,T,lT,m,lm,
                        pack(dd,high,small,fr,seg))

def floor2():
    X=fresh()
    px=yes(X)
    d=fresh()
    goal=Bex(d,suc(X),AND(dy(d),LT(X,twice(d))))
    def top(w,lw,dw,max0):
        bad=hyp(LE(twice(w),X))
        bound=max0(twice(w),under(bad),twiceD(dw))
        high=prove_by_contra(bad.f,add_pos_left(w,pos(dw)),bound)
        return give(goal,w,lw,pair(dw,high))
    return close([X],[px],extremum(dy,suc(X),O,under(le1(px)),one,top,True))
floor_exists=step('floor',floor2())

def log_total():
    X,k,j=vv(1310,3)
    px=yes(X)
    goal=Bex(k,X,AND(log_graph(X,k),A(j,IF(log_graph(X,j),EQ(j,k)))))
    def root(d,ld,raw):
        dd,high=split(raw)
        def chart0(a,T,m,la,lT,lm,data):
            small,f=split(data)
            lower=le_lt(last(ld),small)
            both=law(shared,a,T,m,a,T,m,f,f,d,dd,lower,lower)
            def got(r,lr,twice_raw):
                seg=proj(twice_raw,0)
                hit=intro_log(X,r,d,a,T,m,last(ld),la,lT,lm,dd,high,small,f,seg)
                other=hyp(log_graph(X,j))
                def read(w,b,S,n,lw,lb,lS,ln,info):
                    dw,tall,ok,g,h=split(info,5)
                    def small0(x,y,dx,dy0,ly,top):
                        lt=hyp(LT(x,y))
                        bound=le_le(law(gap2,x,y,dx,dy0,lt),last(ly))
                        return prove_by_contra(lt.f,top,bound)
                    eq=D.anti(small0(w,d,dw,dd,ld,tall),small0(d,w,dd,dw,lw,high))
                    h0=rw(flip(eq),lambda z:segment(b,S,n,z,j),h)
                    agree=law(shared,a,T,m,b,S,n,f,g,d,dd,lower,le_lt(last(ld),ok))
                    def same_index(i,_,pair0):
                        lft,rgt=split(pair0)
                        return trans(law(singleseg,b,S,n,d,j,i,g,h0,rgt),
                                     law(singleseg,a,T,m,d,i,r,f,lft,seg))
                    return get1(agree,same_index)
                single=gen(j,intro(other.f,many_get(other,4,read)))
                return give(goal,r,lt_le(lr,last(ld)),pair(hit,single))
            return get1(both,got)
        return many_get(at(exists_frame,X),3,chart0)
    return close([X],[px],get1(law(floor_exists,X,px),root))
total=step('total',log_total())

def log_rules():
    x,k=vv(1440,2)
    def base(a,T,m,la,lT,lm,raw):
        small,f=split(raw)
        return intro_log(O,Z,O,a,T,m,same(O),la,lT,lm,one,succ_lt(O),small,f,
                         law(startseg,a,T,m,f))
    zero=many_get(at(exists_frame,O),3,base)
    seen=hyp(log_graph(x,k))
    y=fresh()
    lo,hi=hs(LE(twice(x),y),LE(y,suc(twice(x))))
    def read(d,a,T,m,ld,la,lT,lm,body):
        dd,high,small,f,seg=split(body,5)
        bound=le_le(plus_bounds(last(ld),last(ld)),lo)
        lim=adjust(plus_bounds(disc(high),disc(high)),suc(suc(twice(x))),twice(twice(d)))
        top=le_lt(hi,lt_le(succ_lt(suc(twice(x))),lim))
        def larger(b,S,n,lb,lS,ln,data):
            enough,g=split(data)
            less0=le_lt(le_le(D.in_sum(d,d),bound),enough)
            joint=law(shared,a,T,m,b,S,n,f,g,d,dd,le_lt(last(ld),small),less0)
            def got(r,lr,common):
                p,t=split(common)
                eq=law(singleseg,a,T,m,d,r,k,f,p,seg)
                h=rw(eq,lambda v:segment(b,S,n,d,v),t)
                nxt=law(nextseg,b,S,n,d,k,g,less0,h)
                return intro_log(y,suc(k),twice(d),b,S,n,bound,lb,lS,ln,twiceD(dd),
                                 top,enough,g,nxt)
            return get1(joint,got)
        return many_get(at(exists_frame,y),3,larger)
    edge=close([y],[lo,hi],many_get(seen,4,read))
    step1=law(edge,twice(x),same(twice(x)),weak_lt(succ_lt(twice(x))))
    step2=law(edge,suc(twice(x)),weak_lt(succ_lt(twice(x))),same(suc(twice(x))))
    return pair(zero,close([x,k],[seen],pair(step1,step2)))
rules=step('rules',log_rules())
W.finish(pair(total,rules))

"""Supply the tape and the clock from a single logarithmic room inequality."""
from base import *
import lengths as lg
import reuse
from leanless.conditional import opened, parameters, eighth


def dy(x):
    a,c,k=vv(240,3)
    even=Bex(k,suc(a),EQ(twice(k),a))
    return AND(positive(x),Ball(a,suc(x),Ball(c,suc(x),
            chain(EQ(mul(a,c),x),LT(O,a),even))))


def small_power(x):
    # A direct proof for x=1,2.
    a,c,k=vv(240,3)
    even=Bex(k,suc(a),EQ(twice(k),a))
    more=hyp(LT(O,a))
    cap=last(hyp(LT(a,suc(x))))
    if x==O:
        th=absurd(more,cap,even)
    else:
        eq=D.anti(cap,disc(more))
        th=give(even,O,lt_trans(more,succ_lt(a)),flip(eq))
    return pair(pa(6) if x==O else twice_pos(pa(6)),
           intro_all([(a,suc(x)),(c,suc(x))],intros([EQ(mul(a,c),x),more.f],th)))


def log_smaller(px,py,lx,ly,strict):
    x,y=D.data(px)[1],D.data(py)[1]
    ge=hyp(LE(y,x))
    return prove_by_contra(ge.f,strict,lg.monotone(py,px,ly,lx,ge))


def powers(dyprod,one,two0,X,px,s,lx,ls):
    # s < L(X), hence 2^s < X.
    j,y=variables(2)
    def goal(i):
        return Bex(y,X,AND(dy(y),R(y,i)))
    def I(i):
        return IF(LE(i,s),goal(i))
    def put(i,t,binary,logt):
        top=le_lt(hyp(LE(i,s)),ls)
        small=log_smaller(proj(binary,0),px,logt,lx,top)
        return intro(LE(i,s),give(goal(i),t,small,pair(binary,logt)))
    initial=put(Z,O,one,lg.zero)
    later=hyp(LE(suc(j),s))
    prev=use(hyp(I(j)),weak_lt(lt_le(succ_lt(j),later)))
    def step(_,g):
        by,ly=split(g)
        double=rw(norm(mul(two,y),twice(y)),dy,law(dyprod,two,two0,y,by))
        log2y=proj(law(lg.step,y,j,ly),0)
        return put(suc(j),twice(y),double,log2y)
    # Discharge the step bound after opening the previous witness.
    def opened_step(lt,g):
        return use(step(lt,g),later)
    after=intro(later.f,get(prev,y,opened_step))
    return use(at(induction(j,I(j),initial,after),s),same(s))


def rank(A,m,i,z):
    l,r=vv(280,2)
    return AND(dy(z),Bex(l,suc(z),AND(EQ(add(z,l),add(O,mul(A,l))),
          Bex(r,suc(z),EQ(l,add(mul(m,r),i))))))


def make_rank(A,m,h,X,base,dyA,la,px,lx,room,dyprod,one):
    # At index i the chosen z=A^i has log at most (h+2)i.
    i,z,k=variables(3)
    w=V(282)
    s=suc(suc(h))
    pA=proj(dyA,0)
    ps=at(D.zgt,suc(h))
    def logbound(t,v):
        return Bex(k,v,AND(R(v,k),LE(k,mul(s,t))))
    def goal(t):
        return Bex(z,X,AND(rank(A,m,t,z),logbound(t,z)))
    def I(t):
        return IF(LE(t,h),goal(t))
    def store(t,v,rk,pv,u,uv,lv):
        # t <= h < s. Leave strict room to compare logarithms.
        low=lt_le(D.mul_l(ps,le_lt(hyp(LE(t,h)),lt_trans(succ_lt(h),succ_lt(suc(h))))),room)
        tiny=log_smaller(pv,px,uv,lx,le_lt(lv,low))
        logs=give(logbound(t,v),u,lg.log_bound(v,pv,uv),pair(uv,lv))
        return give(goal(t),v,tiny,pair(rk,logs))
    tag=trans(pa(1,O),flip(trans(lift(pa(9,A),lambda t:add(O,t)),pa(1,O))))
    val=flip(trans(pa(1,mul(m,Z)),pa(9,m)))
    zero=emit_witness(-W.expr[-rank(A,m,Z,O)][2],Z,at(D.zgt,O),
              pair(tag,emit_witness(Bex(V(281),suc(O),EQ(Z,add(mul(m,V(281)),Z))),Z,at(D.zgt,O),val)))
    initial=intro(LE(Z,h),store(Z,O,pair(one,zero),pa(6),Z,lg.zero,pa(5,mul(s,Z))))
    later=hyp(LE(suc(i),h))
    prev=use(hyp(I(i)),weak_lt(lt_le(succ_lt(i),later)))
    def extend(_,data):
        rk,lg0=split(data)
        dz,rg=split(rk)
        pz=proj(dz,0)
        dest=mul(A,z)
        dn=law(dyprod,A,dyA,z,dz)
        def tagged(l,ll,info):
            eq,rr=split(info)
            lz=last(ll)
            big=le_lt(pa(5,h),hyp(LT(h,m)))
            large=H(flip(base),D.L(norm(suc(Z),O),add_lt(big,O)))
            cap=left(norm(mul(two,z),twice(z)),D.times_r(disc(large),pz))
            low=under(le_le(plus_bounds(same(z),lz),cap))
            ql=mul(A,l)
            value=combine(lift(eq,lambda v:add(dest,v)),flip(pa(2,dest,O,ql)),
                          lift(pa(3,dest,O),lambda v:add(v,ql)),pa(2,O,dest,ql),lift(flip(pa(14,A,z,l)),suc0))
            def got(r,lr,old):
                size=under(le_le(plus_bounds(lz,last(lr)),cap))
                val1=combine(eq,pa(3,O,ql),lift(base,lambda t:suc(mul(t,l))),
                  lift(distribute_right(m,O,l),suc),lift(one_l(l),lambda t:suc(add(mul(m,l),t))),
                  lift(old,lambda t:suc(add(mul(m,l),t))),
                  lift(flip(pa(2,mul(m,l),mul(m,r),i)),suc),pa(2,add(mul(m,l),mul(m,r)),i,O),
                  lift(flip(pa(14,m,l,r)),lambda t:add(t,suc(i))))
                v=add(z,l)
                rg1=Bex(V(281),suc(dest),EQ(v,add(mul(m,V(281)),suc(i))))
                z1=emit_witness(-W.expr[-rank(A,m,suc(i),dest)][2],v,low,
                          pair(value,give(rg1,add(l,r),size,val1)))
                return pair(dn,z1)
            return many_get(rr,1,got)
        new=many_get(rg,1,tagged)
        def logs(u,lu,entry):
            logz,cap=split(entry)
            def record(v,lv,logv):
                grow=lg.product_bounds(pA,pz,la,logz,logv)[1]
                upper=derive(v,mul(s,suc(i)),grow,cap)
                return store(suc(i),dest,new,proj(dn,0),v,logv,upper)
            return lg.log_of(dest,proj(dn,0),record)
        return many_get(lg0,1,logs)
    after=intro(later.f,get(prev,z,extend))
    obtained=use(at(induction(i,I(i),initial,after),h),same(h))
    return get(obtained,z,lambda l,data:give(Bex(w,suc(X),rank(A,m,h,w)),z,
                                    lt_trans(l,succ_lt(X)),proj(data,0)))


def suc0(t):
    return add(O,t)

def make_clock(A,m,h,X,base,dyA,la,big,frame):
    K=mul(A,X)
    table=law(reuse.copy('curves/tape'),h,A,X,m,big,base,dyA,frame)
    init,write,_,total=split(table,4)
    core=total.f
    for _ in range(2):
        core=W.expr[-W.expr[-core][2]][2]
    core=-W.expr[-W.expr[core][2]][2]
    def read(w,i,v):
        return sub(sub(sub(core,V(8),w),V(9),i),V(5),v)
    j,q,w,u,v,b,c,idx=variables(8)
    i,x,y=vv(87,3)
    def edge(t,r,f):
        return nest([(x,suc(r)),(y,suc(r))],conj(read(f,t,x),read(f,suc(t),y),EQ(y,twice(x))))
    def tick(t,r,f):
        return Ball(i,t,edge(i,r,f))
    def goal(t):
        return nest([(q,A),(w,K)],conj(positive(q),R(q,t),read(w,Z,O),read(w,t,q),tick(t,q,w)))
    def I(t):
        return IF(LE(t,h),goal(t))
    def begin(lw,r):
        none=intro_all([(i,Z)],absurd(hyp(LT(i,Z)),pa(5,i),edge(i,O,w)))
        return emit_witness(goal(Z),O,one_lt,w,lw,pack(pa(6),lg.zero,r,r,none))
    pA=proj(dyA,0)
    one_lt=log_smaller(pa(6),pA,lg.zero,la,at(D.zgt,h))
    initial=intro(LE(Z,h),get(inst(init,O,one_lt),w,begin))
    bound=hyp(LE(suc(j),h))
    lj=last_strict(bound)
    prev=use(hyp(I(j)),weak_lt(lj))
    def extend(lq,lw,data):
        pq,logq,zero,now,old=split(data,5)
        nxt=twice(q)
        pn=twice_pos(pq)
        logn=proj(law(lg.step,q,j,logq),0)
        ln=log_smaller(pn,pA,logn,la,add_lt(lj,O))
        def update(lu,info):
            new,keep=split(info)
            def survive(t,lt,r,lr,store):
                return law(keep,t,lt,r,lr,store)
            first=survive(Z,at(D.zgt,j),O,one_lt,zero)
            last0=survive(j,succ_lt(j),q,lq,now)
            incq=inc(D.in_sum(q,q))
            end=emit_witness(edge(j,nxt,u),q,under(D.in_sum(q,q)),nxt,succ_lt(nxt),pack(last0,new,refl(nxt)))
            less0=hyp(LT(i,j))
            def move(lb,lc,g):
                sb,sc,eq=split(g,3)
                save1=survive(i,lt_trans(less0,succ_lt(j)),b,lt_le(lb,disc(lq)),sb)
                save2=survive(suc(i),add_lt(less0,O),c,lt_le(lc,disc(lq)),sc)
                return emit_witness(edge(i,nxt,u),b,lt_le(lb,incq),c,lt_le(lc,incq),pack(save1,save2,eq))
            prior=wrap_ex(inst(old,i,less0),[b,c],move)
            equal=rw(flip(hyp(EQ(i,j))),lambda d:edge(d,nxt,u),end)
            step=cases(law(D.last,i,j,hyp(LT(i,suc(j)))),prior,equal)
            ticks=intro_all([(i,suc(j))],step)
            return emit_witness(goal(suc(j)),nxt,ln,u,lu,pack(pn,logn,first,new,ticks))
        return get(law(write,j,lj,w,lw,nxt,ln),u,update)
    after=intro(bound.f,wrap_ex(prev,[q,w],extend))
    return use(at(induction(j,I(j),initial,after),h),same(h))

def sufficient(gap):
    """If the log of an available number dominates the squared length, close the gap."""
    a,X,e,k=vv(3800,4)
    h=suc(e)
    s=suc(suc(h))
    Y=eighth(mul(num(8),mul(a,a)))
    big=hyp(LE(num(6),a))
    lx=hyp(R(X,k))
    ly=hyp(R(Y,e))
    px=yes(X)
    room=hyp(LE(mul(s,s),k))
    ps=at(D.zgt,suc(h))
    ls=lt_le(succ_lt(suc(h)),le_le(D.factor(ps,s),room))
    one,two0,dyprod=small_power(O),small_power(two),reuse.copy('capacity/product')
    pa0=lt_le(at(D.zgt,num(5)),big)
    py=prod(at(D.zgt,num(7)),prod(pa0,pa0))
    for _ in range(3):
        py=prod(py,py)
    def radix(A,lt,g):
        dyA,la=split(g)
        pA=proj(dyA,0)
        def pred(m,lm,raw):
            base=trans(raw,pa(3,O,m))
            ample=law(D.pred,h,m,H(base,lg.log_bound(A,pA,la)))
            rk=cut(ample,make_rank(A,m,h,X,base,dyA,la,px,lx,room,dyprod,one))
            clock=make_clock(A,m,h,X,base,dyA,la,ample,rk)
            def complete(q,t,lq,lt,info):
                pq,lq0,zero,top,tick=split(info,5)
                fit=weak_lt(log_smaller(py,pq,ly,lq0,succ_lt(e)))
                return law(gap,a,h,A,X,m,q,h,t,big,ample,base,dyA,rk,lq,same(h),lt,zero,top,tick,fit)
            return many_get(clock,2,complete)
        return gap_value(le1(pA),pred)
    r=many_get(powers(dyprod,one,two0,X,px,suc(h),lx,ls),1,radix)
    return close([a,X,e,k],[big,px,ly,lx,room],r)

"""The bounded graph of the compression. Uniqueness is needed only in reverse."""
from rows import *
import amplify as amp

def width(e):return mul(num(9),e)
def boundary(e,b):return mul(width(e),suc(b))
def marked(a,x,e,b,i,j,y):
    p,c=map(V,[3328,3329])
    body=conj(first(a,x,p,i),mark(p,c),EQ(y,code(width(e),c,j)))
    return nest([(p,suc(a)),(c,suc(b))],body)
def moved(a,x,e,b,i,j,y):
    p,v,M,h,k,l,t,f,N,r=map(V,[3333,3336,3337,3343,3349,3352,3353,3354,3355,3356])
    n=add(x,i)
    d=suc(f)
    carrier=slot(d,p,v,N,h,k,r)
    z=code(twice(e),f,slotno(r,h))
    return nest([(p,suc(a)),(v,suc(n)),(M,suc(n)),(h,suc(n)),(k,suc(n)),(l,suc(n)),
                 (t,a),(f,a),(N,suc(d)),(r,d)],
                conj(slot(n,p,v,M,h,k,l),EQ(j,add(l,h)),first(a,x,p,t),
                     wrapped(a,mul(p,v),i,t,d),carrier,LT(slotno(r,h),twice(e)),EQ(y,add(boundary(e,b),z))))
def route(a,x,e,b,i,j,y):
    return OR(marked(a,x,e,b,i,j,y),moved(a,x,e,b,i,j,y))
def graph(a,x,e,b,z,y):
    i,j=V(3390),V(3391)
    return nest([(i,a),(j,width(e))],AND(EQ(z,code(width(e),i,j)),route(a,x,e,b,i,j,y)))
def parameters():return vv(3392,4)
def instance():
    m,B=V(4),V(7)
    a,x,e,b=parameters()
    d=twice(twice(two))
    return All([a,x,e,b,m,B],amp.target(d,m,B,lambda z,y:graph(a,x,e,b,z,y)))


def capacity(a,e,b):return add(boundary(e,b),mul(twice(e),a))
def packed_lt(w,i,j,pw,li,lj):
    return lt_le(D.under(w,code(w,i,j),pw,i,j,lj,refl(code(w,i,j)))[1],D.times_l(pw,disc(li)))
def no_large(a,n):
    p=V(2040)
    return Ball(p,suc(n),IF(prime(p),LE(p,a)))
def route_exists():
    a,x,e,b,i,j,y=variables(7)
    n=add(x,i)
    w=width(e)
    hs=list(map(hyp,[positive(a),positive(e),R(a,e),LT(a,twice(suc(b))),LT(i,a),LT(j,w),positive(n),over(n,j),no_large(a,n)]))
    pa0,pe,ea,hb,li,lj,pn,tall,small=hs
    goal=Bex(y,capacity(a,e,b),route(a,x,e,b,i,j,y))
    def step(p,v,M,h,k,l,lp,lv,lM,lh,lk,ll,data):
        st,js=split(data)
        hp,pr,hv,div,pk,sl,hk=split(st,7)
        ap=law(small,p,lp,hp)
        def selected(t,lt,ft):
            def main(eq):
                fi=rw(flip(eq),lambda z:first(a,x,p,z),ft)
                def give_code(c,lc,tag):
                    out=code(w,c,j)
                    first0=emit_witness(marked(a,x,e,b,i,j,out),p,under(ap),c,lc,pack(fi,tag,refl(out)))
                    low=packed_lt(w,c,j,le_lt(pa(5,j),lj),lc,lj)
                    bound=lt_le(low,D.in_sum(boundary(e,b),mul(twice(e),a)))
                    return give(goal,out,bound,inject(first0,moved(a,x,e,b,i,j,out)))
                return many_get(law(prime_code,a,b,p,hp,ap,hb),1,give_code)
            def transport(ne):
                u=mul(p,v)
                hu=law(step_power,p,v,hp,hv)
                fit=under(le_le(le_div(pn,div),D.plus_l(x,weak_lt(li))))
                other=law(proj(proj(ft,0),1),i,li,u,fit,hu,div)
                def wrapped_distance(d,ld,raw):
                    pd,du,move=split(raw,3)
                    def shift(f,_,rep):
                        eq=trans(rep,pa(3,O,f))
                        D0=suc(f)
                        lf=H(flip(eq),succ_lt(f))
                        lf=lt_le(lf,last(ld))
                        p0=at(D.zgt,f)
                        dv=rw(eq,lambda z:dvd(u,z),du)
                        wr=rw(eq,lambda z:wrapped(a,u,i,t,z),move)
                        def prior0(N,lN,pr0):
                            end0=le_div(p0,slot_end(D0,p,v,N,hp,pr0,hv,dv))
                            ps=start_pos(pr0,hv)
                            sn=start(N,v)
                            sd=le_le(right(pa(12,p,sn),D.factor(pp(hp),sn)),end0)
                            def position(r,lr,rr):
                                car=pack(hp,pr0,hv,dv,pk,rr,hk)
                                wide=law(doubled_width,D0,p,v,N,h,k,r,a,e,car,pa0,ea,le_le(end0,disc(lf)))
                                z=code(twice(e),f,slotno(r,h))
                                out=add(boundary(e,b),z)
                                result=emit_witness(moved(a,x,e,b,i,j,out),p,under(ap),v,lv,M,lM,h,lh,k,lk,l,ll,
                                    t,lt,f,lf,N,lN,r,lt_le(lr,sd),pack(st,js,ft,wr,car,wide,refl(out)))
                                bound=D.add_l(boundary(e,b),packed_lt(twice(e),f,slotno(r,h),twice_pos(pe),lf,wide))
                                return give(goal,out,bound,inject2(marked(a,x,e,b,i,j,out),result))
                            return log_of(sn,ps,position)
                        return many_get(law(get_prior,D0,p,p0),1,prior0)
                    return gap_value(le1(pd),shift)
                return many_get(law(make_wrap,x,a,u,i,t,proj(hu,0),li,lt,ne,div,other),1,wrapped_distance)
            return decide(EQ(i,t),main,transport)
        return many_get(law(select_row,a,x,p,pa0,hp),1,selected)
    return close([a,x,e,b,i,j],hs,many_get(law(cover_slot,n,j,pn,tall),6,step))


def marked_lt(a,x,e,b,i,j,y,lj,entry):
    def read(p,c,lp,lc,data):
        eq=split(data,3)[2]
        return L(flip(eq),packed_lt(width(e),c,j,le_lt(pa(5,j),lj),lc,lj))
    return many_get(entry,2,read)
def moved_ge(e,b,entry):
    def read(*args):
        eq=split(args[-1],7)[-1]
        z=W.expr[D.data(eq)[1]][2]
        return right(flip(eq),D.in_sum(boundary(e,b),z))
    return many_get(entry,10,read)
def mark_recovery(a,x,e,b,i,j,I,J,y,lj,lJ,m,n):
    def read(p,c,lp,lc,old,q,t,lq,lt,new):
        f,h,eq=split(old,3)
        f2,h2,eq2=split(new,3)
        same,slots=amp.identify(width(e),y,le_lt(pa(5,j),lj),c,j,t,J,lj,lJ,eq,eq2)
        ep=mark_unique(p,q,h,rw(flip(same),lambda k:mark(q,k),h2))
        hq=rw(flip(ep),lambda z:first(a,x,z,I),f2)
        return pair(first_eq(i,I,f,hq),slots)
    return many_get(m,2,lambda *u:many_get(n,2,lambda *v:read(*u,*v)))

def transport_recovery():
    a,x,e,b,i,j,I,J,y=variables(9)
    hs=list(map(hyp,[positive(x),positive(e),LT(i,a),LT(I,a),moved(a,x,e,b,i,j,y),moved(a,x,e,b,I,J,y)]))
    px,pe,li,lI,m,n=hs
    def read(one,other):
        p,v,M,h,k,l,t,f,N,r=one[:10]
        q,V0,M0,H0,K,L0,T,F,N0,R0=other[:10]
        src,js,ft,wi,car,wide,eq=split(one[-1],7)
        src2,js2,ft2,wi2,car2,wide2,eq2=split(other[-1],7)
        s,s2=slotno(r,h),slotno(R0,H0)
        w=twice(e)
        z,z2=code(w,f,s),code(w,F,s2)
        packed=cancel_left(combine(flip(eq),eq2),z,z2)
        ff,ll=amp.identify(w,z,twice_pos(pe),f,s,F,s2,wide,wide2,refl(z),packed)
        d=suc(f)
        tag=rw(flip(ff),lambda t:slot(suc(t),q,V0,N0,H0,K,R0),car2)
        ep,ev,eh=split(law(unique_slot,d,p,v,N,h,k,r,q,V0,N0,H0,K,R0,at(D.zgt,f),car,tag,ll),3)
        et=first_eq(t,T,ft,rw(flip(ep),lambda z:first(a,x,z,T),ft2))
        wrap0=rw(flip(ff),lambda z:wrapped(a,mul(q,V0),I,T,suc(z)),wi2)
        wrap1=rw(flip(et),lambda z:wrapped(a,mul(q,V0),I,z,d),wrap0)
        wrap2=rw(flip(P.both(ep,ev,mul)),lambda z:wrapped(a,z,I,t,d),wrap1)
        hp,pr,hv,_,_,sl,_=split(src,7)
        pu=prod(pp(hp),proj(hv,0))
        ei=law(unique_wrap,a,mul(p,v),i,t,d,I,pu,li,lI,wi,wrap2)
        # Once the row is recovered, the prior factor and its logarithm agree.
        _,pr2,_,_,_,sl2,_=split(src2,7)
        pr2=rw(flip(ei),lambda z:prior(add(x,z),q,M0),pr2)
        pr2=rw(flip(ep),lambda z:prior(add(x,i),z,M0),pr2)
        same=prior_unique(add(x,i),lt_le(px,D.in_sum(x,i)),p,M,M0,pr,pr2)
        sl2=rw(flip(P.both(same,ev,mul)),lambda z:R(z,L0),sl2)
        el=same_log(mul(M,v),start_pos(pr,hv),sl,sl2)
        return pair(ei,combine(js,P.both(el,eh,add),flip(js2)))
    result=many_get(m,10,lambda *u:many_get(n,10,lambda *v:read(u,v)))
    return close([a,x,e,b,i,j,I,J,y],hs,result)

def route_unique(transport):
    a,x,e,b,i,j,I,J,y=variables(9)
    args=[a,x,e,b,i,j,I,J,y]
    hs=list(map(hyp,[positive(x),positive(e),LT(i,a),LT(I,a),LT(j,width(e)),LT(J,width(e)),route(a,x,e,b,i,j,y),route(a,x,e,b,I,J,y)]))
    px,pe,li,lI,lj,lJ,m,n=hs
    goal=AND(EQ(i,I),EQ(j,J))
    def clash(i,j,lj,u,v):
        return absurd(marked_lt(a,x,e,b,i,j,y,lj,u),moved_ge(e,b,v),goal)
    result=either(m,lambda f:either(n,lambda g:mark_recovery(a,x,e,b,i,j,I,J,y,lj,lJ,f,g),
                                       lambda g:clash(i,j,lj,f,g)),
                    lambda f:either(n,lambda g:clash(I,J,lJ,g,f),
                                       lambda g:law(transport,*args,px,pe,li,lI,f,g)))
    return close(args,hs,result)
def setup_routes():
    global exists_route,unique_route
    exists_route=route_exists()
    checkpoint('route existence',intros(log_axioms(),exists_route))
    recover=transport_recovery()
    unique_route=route_unique(recover)
    return checkpoint('route recovery',intros(log_axioms(),pair(exists_route,unique_route)))


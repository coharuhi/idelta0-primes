"""Supply the two specific clock entries and the numerical guards for sampling."""
from common import *
from leanless.rel import setup_log
from leanless.tiny import vs
import reuse
import sys


def supply():
    lg=setup_log('room_logs')
    from leanless import space as f
    X,h,u,M,a,b,c,k,alpha,beta,gamma=f.vv(3800,11)
    s=suc(suc(h))
    px,pa0,pb,pc=map(f.yes,[X,a,b,c])
    lx,ra,rb,rc=map(hyp,[R(X,k),R(a,alpha),R(b,beta),R(c,gamma)])
    room=hyp(LE(mul(s,s),k))
    lu,lm,l0,l1,l2=map(hyp,[LE(u,h),LT(M,h),LT(alpha,u),LT(beta,h),LT(gamma,h)])
    ls=lt_le(f.succ_lt(suc(h)),le_le(D.factor(at(D.zgt,suc(h)),s),room))
    one,two,prod0=f.small_power(W.O),f.small_power(f.two),reuse.copy('capacity/product')
    def radix(A,lt,g0):
        da,la=split(g0)
        def pred(m,lm0,raw):
            base=trans(raw,pa(3,W.O,m))
            ample=f.law(D.pred,h,m,H(base,lg.log_bound(A,proj(da,0),la)))
            rk=cut(ample,f.make_rank(A,m,h,X,base,da,la,px,lx,room,prod0,one))
            clock=f.make_clock(A,m,h,X,base,da,la,ample,rk)
            info=f.law(reuse.copy('curves/tape'),h,A,X,m,ample,base,da,rk)
            _,_,single,total=split(info,4)
            core=total.f
            for _ in range(2):core=W.expr[-W.expr[-core][2]][2]
            core=-W.expr[-W.expr[core][2]][2]
            def complete(q,t,lq,lt0,table):
                pq,lq0,zero,top,tick=split(table,5)
                def read(i,v):return sub(sub(sub(core,V(8),t),V(9),i),V(5),v)
                large=f.log_smaller(pa(6),pq,lg.zero,lq0,lt_le(at(D.zgt,M),D.discard(M,h,lm)))
                i,y,x,z,w,K,N=f.variables(7)
                def goal(j):
                    return Bex(y,suc(q),conj(read(j,y),R(y,j),LT(W.Z,y)))
                def I(j):return IF(LE(j,h),goal(j))
                init=intro(LE(W.Z,h),give(goal(W.Z),W.O,lt_trans(large,at(D.gt,q)),pack(zero,lg.zero,pa(6))))
                nxt=hyp(LE(suc(i),h))
                small=lt_le(at(D.gt,i),nxt)
                before=use(hyp(I(i)),weak_lt(small))
                def step(lx0,lz,data):
                    bit,end,eq=split(data,3)
                    def previous(lw,d0):
                        was,logw,pw=split(d0,3)
                        cap=use(at(D.DISC,q,A),lq)
                        same=f.law(single,t,lt0,i,lt_trans(small,at(D.gt,h)),x,lt_le(lx0,cap),w,lt_le(lw,cap),bit,was)
                        follows=trans(eq,lift(same,twice))
                        logz=rw(flip(follows),lambda v:R(v,suc(i)),proj(f.law(lg.step,w,i,logw),0))
                        return give(goal(suc(i)),z,lz,pack(end,logz,H(flip(follows),twice_pos(pw))))
                    return get(before,w,previous)
                after=intro(nxt.f,wrap_ex(inst(tick,i,small),[x,z],step))
                all0=induction(i,I(i),init,after)
                def at_u(lK,d0):
                    rK,logK,pK=split(d0,3)
                    def at_M(lN,d1):
                        rN,logN,pN=split(d1,3)
                        inside=f.log_smaller(pN,pq,logN,lq0,lm)
                        enough=weak_lt(f.log_smaller(pa0,pK,ra,logK,l0))
                        room1=f.log_smaller(pb,pq,rb,lq0,l1)
                        room2=f.log_smaller(pc,pq,rc,lq0,l2)
                        obj=pack(ample,base,da,rk,zero,top,tick,large,rK,rN,inside,enough,room1,room2)
                        box=[(A,X),(m,suc(A)),(q,A),(t,mul(A,X)),(K,suc(q)),(N,suc(q))]
                        return intro_exists(f.nest(box,obj.f),[(A,lt),(m,lm0),(q,lq),(t,lt0),(K,lK),(N,lN)],obj)
                    return get(f.law(all0,M,weak_lt(lm)),N,at_M)
                return get(f.law(all0,u,lu),K,at_u)
            return f.many_get(clock,2,complete)
        return f.gap_value(f.le1(proj(da,0)),pred)
    r=f.many_get(f.powers(prod0,one,two,X,px,suc(h),lx,ls),1,radix)
    ok=f.close([X,h,u,M,a,b,c,k,alpha,beta,gamma],[px,pa0,pb,pc,lx,ra,rb,rc,room,lu,lm,l0,l1,l2],r)
    W.finish(intros(lg.log_axioms(),ok))


def link(walk=False):
    from concrete import permutation,logarithm
    import inst as specialize
    from leanless.tiny import some
    from leanless.clock import law
    setup('certs/narrow/walk_sampling.lk' if walk else 'certs/narrow/sampling.lk')
    W.subst_lemma=cache(W.subst_lemma)
    total=specialize.copy('log_total_full',EQ,permutation())
    laws=specialize.copy('log_rules_full',EQ,permutation())
    log=logarithm()
    argument=specialize.copy('narrow/room_logs',log)
    room=apply(argument,total,laws)
    tag=V(1710)
    # Supply a uniform family of matrices. This tag runs over earlier
    # product stages and error bounds, after the common frame is chosen.
    def instance(x,y):
        a=add(tag,x)
        return R(suc(add(mul(a,a),x)),y)
    means=specialize.copy('narrow/walk',instance) if walk else reuse.copy('narrow/means')
    Z,O=W.Z,W.O
    X,b0,u,D0,width,Vmax,k,alpha,beta,gamma=variables=vs(1450,10)
    s=suc(b0)
    d=suc(u)
    M=mul(d,twice(mul(s,s)))
    J=add(M,mul(d,suc(s)))
    h=add(J,suc(suc(twice(M))))
    C=mul(M,suc(suc(s)))
    a=mul(twice(width),twice(D0))
    b=mul(C,twice(width))
    c=twice(mul(Vmax,M))
    e=suc(suc(h))
    guards=[LT(Z,X),LT(Z,D0),LT(Z,width),LT(Z,Vmax),log(X,k),log(a,alpha),log(b,beta),log(c,gamma),
          LE(mul(e,e),k),LT(alpha,u),LT(beta,h),LT(gamma,h)]
    px,pD,pw,pV,lx,la,lb,lc,size,lu,l1,l2=map(hyp,guards)
    def prod(x,y):return L(pa(9,D.data(x)[1]),D.mul_l(x,y))
    ps=at(D.zgt,b0)
    pm=prod(at(D.zgt,u),twice_pos(prod(ps,ps)))
    pa0=prod(twice_pos(pw),twice_pos(pD))
    pb=prod(prod(pm,at(D.zgt,suc(s))),twice_pos(pw))
    pc=twice_pos(prod(pV,pm))
    jh=add_pos_left(J,at(D.zgt,suc(twice(M))))
    mh=le_lt(D.in_sum(M,mul(d,suc(s))),jh)
    left0=right(pa(12,suc(s),d),D.factor(at(D.zgt,s),d))
    right0=right(pa(3,mul(d,suc(s)),M),D.in_sum(mul(d,suc(s)),M))
    uh=weak_lt(le_lt(le_le(weak_lt(at(D.gt,u)),le_le(left0,right0)),jh))
    available=law(room,X,h,u,M,a,b,c,k,alpha,beta,gamma,px,pa0,pb,pc,lx,la,lb,lc,size,uh,mh,lu,l1,l2)
    A,m,q,t,K,N=vs(1460,6)
    def got(lA,lm,lq,lt,lK,lN,g):
        big,base,dy,rk,zero,top,tick,q1,rK,rN,inside,enough,qb,qc=split(g,14)
        hs=[big,base,dy,rk,lq,pa(15,h),lt,zero,top,tick,q1,pa(15,h),lK,rK,lN,rN,inside,pw,enough,qb,qc]
        conclusion=apply(at(means,h,A,X,m,q,h,t,b0,u,K,N,D0,width,Vmax),*hs)
        if walk:conclusion=gen(tag,conclusion)
        table=pack(big,base,dy,rk,zero,top,tick,rK,rN,conclusion)
        box=[(A,X),(m,suc(A)),(q,A),(t,mul(A,X)),(K,suc(q)),(N,suc(q))]
        return intro_exists(some(box,table.f),[(A,lA),(m,lm),(q,lq),(t,lt),(K,lK),(N,lN)],table)
    out=wrap_ex(available,[A,m,q,t,K,N],got)
    W.finish(pack(total,laws,gens(variables,intros(guards,out))))


if __name__=='__main__':
    sys.setrecursionlimit(50000)
    if len(sys.argv)>1:link(sys.argv[1]=='walk')
    else:supply()

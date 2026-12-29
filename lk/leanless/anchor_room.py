"""Uniform arithmetic for the anchor sampler. Uses the concrete binary
logarithm and bounded induction. All exponentiations below are fixed terms.
"""
from common import *
from leanless import decay as db
from leanless.tiny import vs
from leanless.scale import doublings as dbl,squares as sq,mul_le,increase
from leanless.rel import setup_log
from proof.library.large_normal import setup_normal
import polynomial as P
import sys


def pluslen(px,py,lx,ly,body):
    x,y=D.data(px)[1],D.data(py)[1]
    z=mul(x,y)
    pz=f.prod(px,py)
    def got(i,_,lz):
        lo,hi=lg.product_bounds(px,py,lx,ly,lz)
        a,b=D.data(lx)[1],D.data(ly)[1]
        m,n=vs(2340,2)
        lemma=gens([m,n],norm(suc(suc(add(m,n))),add(suc(m),suc(n))))
        up=right(at(lemma,a,b),D.add_r(hi,O))
        return body(z,pz,lz,lo,up)
    return lg.log_of(z,pz,got)


def lowerpower(x,px,lx,depth,body):
    def go(x,px,lx,prior,d):
        if not d:return body(x,px,lx,prior)
        def done(y,py,ly,lo,_):
            return go(y,py,ly,le_le(plus_bounds(prior,prior),lo),d-1)
        return pluslen(px,px,lx,lx,done)
    return go(x,px,lx,pa(15,D.data(lx)[1]),depth)


def fit_list(H,L,ph,lh,large):
    # For L>=256, (2^46 (L+1))^2 < H.  Use log(L+1)<=L/16+4.
    def rem(q,d,lq,ld,eq):
        small,high=D.under(num(16),L,at(D.zgt,num(15)),q,d,ld,eq)
        right0=right(norm(mul(num(16),suc(q)),dbl(suc(q),4)),f.disc(high))
        def upper(ell,_,total):
          def short(j,_,entry):
            x,p,log=db.log_double(suc(q),at(D.zgt,q),entry,4)
            first=lg.monotone(at(D.zgt,L),p,total,log,right0)
            bound=D.from_succ(j,q,lg.log_bound(suc(q),at(D.zgt,q),entry))
            for _ in range(4):bound=D.add_r(bound,O)
            narrow=le_le(first,bound)
            t,pt,lt=db.log_double(suc(L),at(D.zgt,L),total,46)
            def complete(x,px,lx,_,width):
                # 2*(log(L+1)+47)<=2q+102, and 16q<=L.
                e=twice(suc(D.data(lt)[1]))
                lhs=mul(num(8),e)
                rhs=mul(num(8),L)
                r=derive(lhs,rhs,increase(narrow,4),small,P.scale(num(7),large),pa(5,num(976)))
                s=le_le(width,cancel_times(at(D.zgt,num(7)),r))
                return f.log_smaller(px,ph,lx,lh,f.last_strict(s))
            return pluslen(pt,pt,lt,lt,complete)
          return lg.log_of(suc(q),at(D.zgt,q),short)
        return lg.log_of(suc(L),at(D.zgt,L),upper)
    return f.divide(L,num(16),at(D.zgt,num(15)),rem)


def proof():
    H,L,n,j,c,A,p,v,E=xs=vs(2320,9)
    z=suc(L)
    u=dbl(z,7)
    w=add(u,dbl(u,3))
    tail=add(twice(v),O)
    b=add(add(twice(suc(j)),suc(j)),tail)
    R0=mul(sq(H,9),sq(H,1))
    M=mul(sq(A,1),twice(sq(p,1)))
    ph,lh,big,pn,ln,domain,precision,pa0,la,pp,lp,lv,cost=hs=map(hyp,[
        LT(Z,H),R(H,L),LE(dbl(O,256),H),LT(Z,n),R(n,j),LE(n,sq(H,42)),
        LE(c,sq(H,9)),LT(Z,A),R(A,w),LT(Z,p),R(p,v),LE(v,twice(w)),LE(mul(R0,E),M)])
    hs=[ph,lh,big,pn,ln,domain,precision,pa0,la,pp,lp,lv,cost]
    t,pt,lt=db.log_double(O,pa(6),lg.zero,256)
    high=left(norm(D.data(lt)[1],num(256)),lg.monotone(pt,ph,lt,lh,big))
    capacity=fit_list(H,L,ph,lh,high)
    print('fit list',W.total_lines,flush=True)
    U=dbl(z,42)
    graph=dbl(z,46)
    lo0=use(pa(7,z),at(D.zgt,L))
    def grow(pos0,n,d):
        for i in range(d):
            pos0=le_le(pos0,D.in_sum(n,n))
            n=twice(n)
        return pos0
    # v<=18*2^7 z <= U.
    _,fix,deduce=setup_normal([u])
    s0=deduce(twice(w),dbl(u,5),P.scale(num(14),pa(5,u)))
    vsmall=le_le(lv,grow(s0,dbl(u,5),30))
    sm=grow(lo0,z,42)
    def upper(y,py,ly,bound):
        step=lg.monotone(pn,py,ln,ly,domain)
        lj=le_le(D.add_r(step,O),bound)
        _,fix,deduce=setup_normal([U,suc(j)])
        large=deduce(add(add(b,O),twice(O)),graph,lj,lj,lj,vsmall,vsmall,*[sm]*4,*[pa(5,U)]*7)
        return left(norm(add(add(b,O),twice(O)),suc(suc(suc(b)))),large)
    cap=db.upper_power(H,ph,lh,42,upper)
    budget=le_lt(mul_le(cap,cap),capacity)
    print('word',W.total_lines,flush=True)
    b2=le_le(D.in_sum(b,O),le_le(D.in_sum(suc(b),O),D.in_sum(suc(suc(b)),O)))
    bfit=le_lt(le_le(b2,D.factor(at(D.zgt,suc(suc(b))),suc(suc(suc(b))))),budget)
    js=le_le(weak_lt(at(D.gt,j)),le_le(right(pa(3,suc(j),twice(suc(j))),D.in_sum(suc(j),twice(suc(j)))),
               D.in_sum(add(twice(suc(j)),suc(j)),tail)))
    jfit=le_lt(js,bfit)
    descr=le_lt(mul_le(le_le(js,b2),le_le(D.in_sum(suc(b),O),D.in_sum(suc(suc(b)),O))),budget)
    def powpos(d):
        pr=ph
        for i in range(d):pr=f.prod(pr,pr)
        return pr
    # 2b r^2 <= H^1024 H^128. This product has log less than w.
    two=grow(pa(15,twice(O)),twice(O),255)
    b0=left(norm(mul(twice(O),b),twice(b)),mul_le(le_le(two,big),weak_lt(bfit)))
    k=sq(H,9)
    x=sq(H,1)
    k2=sq(k,1)
    x2=sq(x,1)
    x4=le_le(D.factor(powpos(1),x),pa(15,x2))
    t3=mul_le(x4,pa(15,x2))
    for i in range(3,7):t3=le_le(t3,D.factor(powpos(i),sq(H,i)))

    base=mul_le(b0,pa(15,sq(R0,1)))
    eq=combine(lift(flip(db.combine_powers(k,x,refl(R0),1)),lambda z:mul(x,z)),
               flip(pa(11,x,k2,x2)),lift(pa(12,x,k2),lambda z:mul(z,x2)),pa(11,k2,x,x2))
    small=le_le(right(eq,base),D.times_l(powpos(10),t3))
    def pwr(y,py,ly,up):
        def pwr2(t,pt,lt,up2):
            def top(d,pd,ld,_,upper):
                narrow=right(pa(3,dbl(u,3),u),le_le(upper,plus_bounds(up,up2)))
                return le_lt(small,f.log_smaller(pd,pa0,ld,la,f.last_strict(narrow)))
            return pluslen(py,pt,ly,lt,top)
        return db.upper_power(H,ph,lh,7,pwr2)
    condition=db.upper_power(H,ph,lh,10,pwr)
    print('matrix',W.total_lines,flush=True)
    # c j < r, so c j E < M even when E=0.
    cj=le_lt(mul_le(precision,pa(15,j)),D.mul_l(powpos(9),lt_le(jfit,D.factor(ph,H))))
    pm=f.prod(f.prod(pa0,pa0),twice_pos(f.prod(pp,pp)))
    t=mul(c,mul(j,E))
    payment=caseZero(E,lambda e:D.L(combine(flip(pa(9,c)),lift(flip(pa(9,j)),lambda i:mul(c,i)),
                       lift(e,lambda i:mul(c,mul(j,i)))),pm),
                       lambda pe:D.L(pa(11,c,j,E),lt_le(D.mul_lt(cj,pe),cost)))
    def sq0(x,px,lx,_,w0):
        def sq1(y,py,ly,__,v0):
            p2=twice_pos(py)
            l2=proj(f.law(lg.step,y,D.data(ly)[1],ly),0)
            def sum0(z,pz,lz,_,bound):
                def lim(d,pd,ld,down):
                    # 2(w+1)+2(v+1)+1 <= 54*2^7(L+1)+5.
                    _,fix1,ex=setup_normal([u])
                    h=le_le(bound,plus_bounds(w0,D.add_r(v0,O)))
                    raw=ex(D.data(h)[0],add(mul(num(54),u),num(5)),lv,lv)
                    low=derive(add(mul(num(54),suc(L)),O),dbl(L,6),
                               P.scale(num(10),derive(num(6),L,high,pa(5,num(250)))),pa(5,num(5)))
                    delta=grow(pa(15,O),O,7)
                    FIVE=left(norm(dbl(O,7),add(num(5),num(123))),pa(15,dbl(O,7)))
                    five=le_le(D.in_sum(num(5),num(123)),FIVE)
                    _,fix2,_=setup_normal([suc(L),L])
                    # Distribute the seven doubles without building a 6912-term normal form.
                    a54=mul(num(54),suc(L))
                    eq=refl(add(a54,O))
                    for i in range(7):
                        eq=combine(lift(eq,twice),four(mul(num(54),dbl(suc(L),i)),dbl(O,i),
                                    mul(num(54),dbl(suc(L),i)),dbl(O,i)),
                                    lift(flip(pa(14,num(54),dbl(suc(L),i),dbl(suc(L),i))),lambda z:add(z,dbl(O,i+1))))
                    use_low=left(eq,increase(low,7))
                    go=le_le(plus_bounds(pa(15,mul(num(54),u)),five),use_low)
                    bits=le_le(le_le(h,raw),le_le(go,down))
                    return f.log_smaller(pz,pd,lz,ld,f.last_strict(bits))
                return lowerpower(H,ph,lh,13,lim)
            return pluslen(px,p2,lx,l2,sum0)
        return pluslen(pp,pp,lp,lp,sq1)
    size=pluslen(pa0,pa0,la,la,sq0)
    return f.close(xs,hs,pack(budget,descr,condition,payment,pm,size))


def main():
    global lg,f,O,Z,norm,adj,derive,num
    lg=setup_log('anchor_logs')
    from leanless import space as f
    O,Z=W.O,W.Z
    norm,adj,derive=setup_normal()
    num=f.num
    for name in ('lg','f','O','Z','norm','adj','derive','num'):setattr(db,name,globals()[name])
    result=proof()
    W.finish(intros(lg.log_axioms(),result))
    print('room',W.total_lines,len(W.expr),flush=True)


def link():
    from concrete import permutation,logarithm
    import inst as specialize
    setup('certs/narrow/anchor_room.lk')
    W.subst_lemma=cache(W.subst_lemma)
    total=specialize.copy('log_total_full',EQ,permutation())
    laws=specialize.copy('log_rules_full',EQ,permutation())
    result=apply(specialize.copy('narrow/anchor_logs',logarithm()),total,laws)
    W.finish(pack(total,laws,result))
    print('linked',W.total_lines,len(W.expr),flush=True)


if __name__=='__main__':
    sys.setrecursionlimit(50000)
    if len(sys.argv)>1:link()
    else:main()

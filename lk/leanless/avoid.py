"""Supply all the sizes and budgets in predict.lk from one binary clock."""
import leanless.clock as clk
from leanless.clock import *
from leanless.curve import F
import reuse


def main():
    global h,A,U,m,Q,L,T,Z,O,G,strict,mul_rule,derive,norm,adj
    clk.init('certs/narrow/avoid.lk')
    h,A,U,m,Q,L,T=Y.params()
    Z,O=W.Z,W.O
    G,mul_rule=clk.G,clk.mul_rule
    norm,adj,derive=clk.norm,clk.adj,clk.derive
    mask=reuse.copy('narrow/predict')
    b,u,K,N=vs(1100,4)
    d=suc(u)
    s=suc(b)
    sqs=mul(s,s)
    R0=twice(sqs)
    M=mul(d,R0)
    J=add(M,mul(d,suc(s)))
    tau=mul(d,suc(suc(s)))
    P0=mul(d,suc(add(twice(mul(b,b)),twice(twice(b)))))
    e=add(P0,u)
    cap=add(J,suc(suc(twice(M))))
    room=hyp(LE(cap,L))
    two=twice(O)
    lK=hyp(LT(K,suc(Q)))
    rK=hyp(read(u,K))
    lN=hyp(LT(N,suc(Q)))
    rN=hyp(read(M,N))
    jM,oneM=norm(suc(e),M),norm(add(tau,P0),J)
    low=left(flip(jM),D.in_sum(M,mul(d,suc(s))))
    up=le_le(D.in_sum(J,suc(suc(twice(M)))),room)
    jL=le_lt(pa(15,J),lt_le(add_pos_left(J,at(D.zgt,suc(twice(M)))),room))
    ml=le_lt(D.in_sum(M,mul(d,suc(s))),jL)
    nl=rise(M,N,lN,rN,L,pa(15,L),Q,at(D.gt,Q),Y.top,ml)
    # P0=d*(2s^2-1), so P0+u=M-1 and P0+tau=J.
    bj=D.in_sum(P0,u)
    ej=le_le(weak_lt(at(D.gt,e)),low)
    tj=right(oneM,D.in_sum(tau,P0))
    def loc(i,ij,x,fn):
        il=le_lt(ij,jL)
        def got(lx,r,large,pos):
            small=rise(i,x,lx,r,L,pa(15,L),Q,at(D.gt,Q),Y.top,il)
            return fn(lx,r,large,pos,small)
        return take(i,weak_lt(il),x,got)
    def times(i,x,lx,rx,j,y,ly,ry,k,lk,z,lz,rz):
        plus=norm(add(i,j),k)
        return law(mul_rule,i,x,lx,rx,j,left(flip(plus),lk),y,ly,z,lz,ry,
                   rw(flip(plus),lambda t:read(t,z),rz))
    # Reuse the same tape for the trial count and the weight scales.
    i,y,z=vs(603,3)
    li=hyp(LT(i,suc(J)))
    il=le_lt(D.from_succ(i,J,li),jL)
    def pow0(lz,rz,large,pos):
        lo=rise(i,z,lz,rz,L,pa(15,L),Q,at(D.gt,Q),Y.top,il)
        return give(Bex(z,Q,AND(LT(Z,z),read(i,z))),z,lo,pair(pos,rz))
    powers=intro_all([(i,suc(J))],take(i,weak_lt(il),z,pow0))
    rx,ry=hyp(read(i,y)),hyp(read(suc(i),z))
    rule=doubling(i,lt_trans(hyp(LT(i,J)),jL),y,lt_trans(hyp(LT(y,Q)),at(D.gt,Q)),
                  z,lt_trans(hyp(LT(z,Q)),at(D.gt,Q)),rx,ry)
    rule=intro_all([(i,J),(y,Q),(z,Q)],intros([rx.f,ry.f],rule))
    ticks=short_tick(M,weak_lt(ml),N,lN,rN)
    # A numerical upper bound on the width of the root.
    B,stride,p0,p1,n2,n3,n4,n5=vs(1105,8)
    def budget(lp,rp,pp,am,pn):
        ev=twice(M)
        g1,g2=suc(ev),suc(suc(ev))
        l2=le_le(right(pa(3,g2,J),D.in_sum(g2,J)),room)
        l1=lt_le(at(D.gt,g1),l2)
        l0=lt_trans(at(D.gt,ev),l1)
        nlarge=le_lt(D.factor(at(D.zgt,u),R0),am)
        rr=le_le(P.scale(R0,weak_lt(nlarge)),left(pa(12,N,R0),P.scale(N,weak_lt(nlarge))))
        # R0 < N gives 3 R0^2 < 4 N^2.
        f=F(R0,Z)
        rem=derive(f,add(twice(mul(N,N)),mul(N,N)),rr,rr,rr)
        positive=D.L(pa(9,N),D.mul_l(pn,pn))
        bigger=le_lt(rem,H(norm(add(add(twice(mul(N,N)),mul(N,N)),mul(N,N)),
                               twice(twice(mul(N,N)))),add_pos_left(add(twice(mul(N,N)),mul(N,N)),positive)))
        def next2(ln2,rn2,_,__):
            eq=times(M,N,lN,rN,M,N,lN,rN,ev,weak_lt(l0),n2,ln2,rn2)
            def next3(ln3,rn3,_,__):
                e3=doubling(ev,l0,n2,ln2,n3,ln3,rn2,rn3)
                def next4(ln4,rn4,_,__):
                    e4=doubling(g1,l1,n3,ln3,n4,ln4,rn3,rn4)
                    before=combine(lift(eq,lambda t:twice(twice(t))),lift(flip(e3),twice),flip(e4))
                    def next5(ln5,rn5,_,__):
                        mul0=times(J,p0,lp,rp,g2,n4,ln4,rn4,cap,room,n5,ln5,rn5)
                        return lt_le(H(mul0,D.mul_l(pp,H(before,bigger))),D.from_succ(n5,Q,ln5))
                    return take(cap,room,n5,next5)
                return take(g2,l2,n4,next4)
            return take(g1,weak_lt(l1),n3,next3)
        return take(ev,weak_lt(l0),n2,next2)
    def given(lB,rB,big,pB,_):
        eq=doubling(e,lt_le(at(D.gt,e),le_le(low,up)),B,lB,N,lN,rB,
                    rw(flip(jM),lambda t:read(t,N),rN))
        posP=D.L(pa(9,d),D.mul_l(at(D.zgt,u),at(D.zgt,add(twice(mul(b,b)),twice(twice(b))))))
        bigB=le_lt(le_le(use(pa(7,P0),posP),bj),big)
        def num0(lt,rt,am,pn):
            same=limit(M,weak_lt(ml),N,lN,V(1115),lt,rN,rt)
            height=H(flip(same),am)
            posN=H(flip(same),pn)
            def getstride(ls,rs,_,ps,__):
                fit=times(P0,stride,ls,rs,u,K,lK,rK,e,le_le(ej,up),B,lB,rB)
                def high(lp,rp,_,pp,small):
                    cost=budget(lp,rp,pp,height,posN)
                    def cut0(lo,ro,_,po,small1):
                        widths=times(tau,p1,lo,ro,P0,stride,ls,rs,J,up,p0,lp,rp)
                        pay=trans(lift(flip(widths),lambda v:mul(v,F(R0,Z))),
                                norm(mul(mul(p1,stride),F(R0,Z)),mul(mul(p1,F(R0,Z)),stride)))
                        lemma=at(mask,h,A,U,m,B,M,T,Q,b,J,T,K,p0,tau,p1,stride,d)
                        above=lt_trans(nl,Y.qroom)
                        def to2(proof,body):
                            return rw(eq,body,proof)
                        tick2=to2(ticks,lambda v:tickbody(M,v))
                        return apply(lemma,*map(hyp,Y.frame),D.L(eq,above),le_le(weak_lt(ml),Y.ht),
                            Y.wt,Y.tb,to2(rN,lambda v:read(M,v)),tick2,Y.qroom,hyp(LT(O,Q)),
                            le_le(up,Y.ht),Y.wt,powers,rule,rp,small,ro,small1,tj,D.L(eq,nl),cost,
                            bigB,ps,same_le(fit),same_le(pay),lt_trans(height,nl),refl(M),refl(J),refl(tau))
                    return loc(tau,tj,p1,cut0)
                return loc(J,pa(15,J),p0,high)
            return loc(P0,le_le(bj,ej),stride,getstride)
        pr=take(M,weak_lt(ml),V(1115),num0)
        return rw(flip(eq),lambda v:sub(open_formula(pr.f),V(1117),v),pr)
    def tickbody(n,r):
        i,x,y=vs(87,3)
        return Ball(i,n,some([(x,suc(r)),(y,suc(r))],conj(read(i,x),read(suc(i),y),EQ(y,twice(x)))))
    def open_formula(f):
        _,x,body=W.expr[f]
        return Bex(x,V(1117),-W.expr[-body][2])
    answer=loc(e,ej,B,given)
    guards=[*Y.assumptions(),LT(O,Q),room.f,lK.f,rK.f,lN.f,rN.f]
    W.finish(gens([*Y.params(),b,u,K,N],intros(guards,answer)))


if __name__=='__main__':main()

"""Ordinary PHP for an arbitrary number of inputs and up to
(1+floor(log2(X+1)))^12 holes. Free R with no functionality hypothesis.
Construct a literal proof from the 16-level capacity and tape theorems.
"""
from leanless.orbit.logspace import *
from arithmetic import next_gt
import rectangle


def main(kit,path,phase='closed'):
    global Z,O,M,n,X,H,Y,j,h,B,m,a,wit,i,k,c,d,b,r,t,y,l,crash,covered,active,pigeon,raw,logread
    setup(str(path))
    W.out.name=str(path)
    W.subst_lemma=cache(W.subst_lemma)
    P.init()
    Z,O=W.Z,W.O
    M,n,X,H,Y,j,h,B,m,a,wit,i,k,c,d,b,r,t,y,l=vs(7000,20)
    # P(X): log(X+1)=j. The padding proof supplies Y,H much larger.
    total=specialize.copy('log_total_full',EQ,permutation())
    laws=specialize.copy('log_rules_full',EQ,permutation())
    log=logarithm()
    jump=apply(specialize.copy('jump',log,directory=kit),total,laws)
    stats('logarithmic padding')
    capacity=specialize.copy('capacity',R,directory=kit)
    active=lambda t0,cutoff:Bex(wit,cutoff,R(wit,t0))
    rectangle.R=active
    counts=specialize.copy('frame',lambda j0,v:rectangle.pulse(j0,v,a),directory=kit)
    stats('indicator of an occupied hole')
    covered=Ball(i,M,Bex(y,n,R(i,y)))
    crash=Bex(i,M,Bex(k,M,Bex(y,n,AND(R(i,y),AND(R(k,y),-EQ(i,k))))))
    def inner(lj,lh,data):
        read,pos,large,high,small=split(data,5)
        prepared=apply(at(capacity,Y,H),pos,large,high)
        cutoff=hyp(LE(n,length_bound(suc(j),True)))
        def columns(lh0,lb,lm,data0):
            ample,base,dy,rk,pos0,one,limit,span,under=split(data0,9)
            cap=le_le(le_le(cutoff,length_mono(small,True)),span)
            posk=lt_le(pos0,under)
            for _ in range(9):posk=product(posk,posk)
            fit=le_lt(P.scale(squares(h,4),use(pa(7,squares(H,9)),posk)),limit)
            pulse0,pulse1,pulse2=rectangle.pulse_steps(a)
            t0,v,x0,y0=map(V,[1550,1560,1570,1571])
            valid=hyp(rectangle.pulse(t0,v,a))
            small0=le_lt(use(at(pulse1,t0,v),valid),one)
            val=Bex(v,B,valid.f)
            given0=gen(t0,unpack(at(pulse0,t0),v,lambda proof:give(val,v,cut(proof,small0),proof)))
            bounded=gen(t0,intro_all([(x0,B)],at(pulse1,t0,x0)))
            single=gen(t0,intro_all([(x0,B),(y0,B)],at(pulse2,t0,x0,y0)))
            ready=apply(at(counts,h,B,Y,m,n,O),ample,base,dy,rk,one,given0,bounded,single,
                        pos0,fit,cap)
            prefix=gen(a,ready)
            stats('occupied prefix laws')
            if phase=='frame':return prefix
            return finish_php(prefix,one,phase)
        out=wrap_ex(prepared,[h,B,m],columns)
        claim=gen(n,intro(cutoff.f,out))
        core=pair(read,claim)
        return give(Bex(j,suc(X),core.f),j,lj,core)
    closed=gen(X,unpack(at(jump,X),Y,lambda body:wrap_ex(body,[j,H],inner)))
    finish(closed)


def collision(x,z,hole,lx,lz,ly,rx,rz,xz):
    def at0(f,var,arg):return W.sub(W.expr[f][2],var,arg)
    goal=crash
    g1=-W.expr[-at0(goal,i,x)][2]
    g2=-W.expr[-at0(g1,k,z)][2]
    return give(goal,x,lx,give(g1,z,lz,give(g2,hole,ly,pack(rx,rz,xz))))


def finish_php(prefix,one,phase):
    exist,bound,single,base,step=split(at(prefix,i),5)
    new,_,_,newzero,newstep=split(at(prefix,suc(i)),5)
    t0,v=V(1550),V(1560)
    graph=-W.expr[-W.expr[at(exist,t0).f][2]][2]
    @cache
    def C(p0,t1,v0):return W.sub(W.sub(W.sub(graph,i,p0),t0,t1),v,v0)
    assert at(exist,t).f==Bex(v,B,C(i,t,v))
    def entry(p0,s,val):return [(val,B)],C(p0,s,val)
    def row(s):
        return [LT(c,B),C(i,s,c),LT(d,B),C(suc(i),s,d)]
    def test(s):
        return IF(LE(s,n),Ball(c,B,IF(C(i,s,c),Ball(d,B,IF(C(suc(i),s,d),
                                       AND(LE(c,d),IF(LT(y,s),LT(c,d))))))))
    li=hyp(LT(i,M))
    hy=hyp(R(i,y))
    ly=hyp(LT(y,n))
    no=hyp(-crash)
    def wake(s):
        old=hyp(active(s,i))
        goal=active(s,suc(i))
        def add0(lw,rw0):
            return give(goal,wit,lt_trans(lw,next_gt(i)),rw0)
        return intro(old.f,get(old,wit,add0))
    def unused():
        old=hyp(active(y,i))
        def bad(lw,rw0):
            ne=prove_by_contra(EQ(wit,i),D.L(hyp(EQ(wit,i)),lw),pa(15,i))
            return collision(wit,i,y,lt_trans(lw,li),li,ly,rw0,hy,ne)
        return prove_by_contra(old.f,get(old,wit,bad),no)
    if phase=='intro':return close([M,i,y],[li,ly,hy,no],unused())
    lc,sc,ld,sd=given(row(Z))
    l0=use(inst(base,c,lc),sc)
    r0=use(inst(newzero,d,ld),sd)
    comparison=right(flip(r0),same_le(l0))
    impossible=absurd(hyp(LT(y,Z)),pa(5,y),LT(c,d))
    first=intros([LE(Z,n)],gen(c,intros([lc.f,sc.f],gen(d,intros([ld.f,sd.f],
                   pair(comparison,intro(LT(y,Z),impossible)))))))
    assert first.f==test(Z)
    f=test(t)
    later=hyp(LE(suc(t),n))
    before=lt_le(next_gt(t),later)
    lc,sc,ld,sd=given(row(suc(t)))
    def advance(lb,sb,lr,sr):
        prev=apply(at(use(hyp(f),weak_lt(before)),b),lb,sb)
        weak0,strong=split(apply(at(prev,r),lr,sr))
        def inc(law0,cut0,cap0,seen0,back,lold,sold,occurs):
            val=O if occurs.f>0 else Z
            fact0=active(t,cut0)
            def value(guard,u):
                eq=EQ(val,u)
                return intro(guard,refl(u) if val==u else absurd(occurs,hyp(guard),eq))
            pulse=pair(value(fact0,O),value(-fact0,Z))
            small=one if val==O else lt_trans(pa(6),one)
            ready=use(inst(inst(law0,t,before),cap0[0],cap0[1]),seen0)
            eq0=use(inst(ready,back,lold),sold)
            return val,use(inst(eq0,val,small),pulse)
        def compare(ro,rn):
            u,eu=inc(step,i,(c,lc),sc,b,lb,sb,ro)
            w,ew=inc(newstep,suc(i),(d,ld),sd,r,lr,sr,rn)
            gain=pa(15,u) if u==w else pa(5,O)
            weak1=plus_bounds(weak0,gain)
            def strict(pr):
                def early(lt0):return lt_le(add_lt(use(strong,lt0),u),D.plus_l(r,gain))
                def exact(eq0):
                    goal=LT(add(b,u),add(r,w))
                    if u==O:
                        return absurd(rw(flip(eq0),lambda z:active(z,i),ro),unused(),goal)
                    if w==Z:
                        now=give(active(y,suc(i)),i,next_gt(i),hy)
                        return absurd(rw(eq0,lambda z:active(z,suc(i)),now),rn,goal)
                    return le_lt(D.add_r(weak0,Z),D.add_l(r,pa(6)))
                return with_le(D.from_succ(y,t,pr),early,exact)
            p0=pair(weak1,intro(LT(y,suc(t)),strict(hyp(LT(y,suc(t))))))
            tied=rw(flip(ew),lambda v0:AND(LE(add(b,u),v0),
                               IF(LT(y,suc(t)),LT(add(b,u),v0))),p0)
            return rw(flip(eu),lambda v0:AND(LE(v0,d),IF(LT(y,suc(t)),LT(v0,d))),tied)
        def present(ro):return compare(ro,use(wake(t),ro))
        def missing(ro):return decide(active(t,suc(i)),lambda rn:compare(ro,rn),lambda rn:compare(ro,rn))
        return decide(active(t,i),present,missing)
    second=get(at(exist,t),b,lambda a0,a1:get(at(new,t),r,lambda a2,a3:advance(a0,a1,a2,a3)))
    later0=intro(later.f,gen(c,intros([lc.f,sc.f],gen(d,intros([ld.f,sd.f],second)))))
    top=induction(t,f,first,later0)
    inside=apply(at(use(at(top,n),pa(15,n)),c),hyp(LT(c,B)),hyp(C(i,n,c)))
    gain=apply(at(inside,d),hyp(LT(d,B)),hyp(C(suc(i),n,d)))
    improved=use(proj(gain,1),ly)
    if phase=='gain':
        return close([M,i,y,c,d],[li,ly,hy,no,*row(n)],improved)
    # Add inputs one at a time, keeping the count of occupied holes.
    def outer(a):
        return IF(LE(a,M),Ball(c,B,IF(C(a,n,c),LE(a,c))))
    start0=intro(LE(Z,M),gen(c,intros([LT(c,B),C(Z,n,c)],pa(5,c))))
    gate=hyp(LE(suc(i),M))
    li0=lt_le(next_gt(i),gate)
    fresh=hyp(C(suc(i),n,d))
    capd=hyp(LT(d,B))
    def use_input(hit0,slot):
        def old(lc0,sc0):
            large=apply(at(use(hyp(outer(i)),weak_lt(li0)),c),lc0,sc0)
            gt0=improved
            for known in [li0,hit0,slot,lc0,sc0]:
                if known.f in gt0.ctx:gt0=cut(known,gt0)
            return D.discard(i,d,le_lt(large,gt0))
        return get(at(exist,n),c,old)
    greater=get(inst(hyp(covered),i,li0),y,use_input)
    changed=gen(d,intros([capd.f,fresh.f],greater))
    match=intro_all([(c,B)],intro(C(suc(i),n,c),apply(at(changed,c),hyp(LT(c,B)),hyp(C(suc(i),n,c)))))
    outer_top=induction(i,outer(i),start0,intro(gate.f,match))
    def closed(lc0,sc0):
        lo=apply(at(use(at(outer_top,M),pa(15,M)),c),lc0,sc0)
        hi=right(pa(10,n),apply(at(at(split(at(prefix,M),5)[1],n),c),lc0,sc0))
        return le_le(lo,hi)
    small=get(at(split(at(prefix,M),5)[0],n),c,closed)
    bad=prove_by_contra(-crash,hyp(LT(n,M)),small)
    return gens([M],intros([LT(n,M),covered],bad))


if __name__=='__main__':
    packed.install()
    main(Path(sys.argv[1]),sys.argv[2],sys.argv[3] if len(sys.argv)>3 else 'closed')

"""A literal LK proof of a nested sum with a two-occurrence output graph."""
from compose import *
from leanless.smooth.tools import *
from leanless.orbit.logspace import length_bound,squares
from leanless.scale import mul_le
from leanless.fastsum import change


def pulse_steps(a):
    O,Z=W.O,W.Z
    t,v,x,y=map(V,[1550,1560,1570,1571])
    target=E(v,pulse(t,v,a))
    hit=R(t,a)
    def have(pr):
        val=pair(intro(hit,refl(O)),intro(-hit,absurd(pr,hyp(-hit),EQ(O,Z))))
        return choose(target,O,val)
    def miss(pr):
        val=pair(intro(hit,absurd(pr,hyp(hit),EQ(Z,O))),intro(-hit,refl(Z)))
        return choose(target,Z,val)
    total=gen(t,decide(hit,have,miss))
    a1,a0=split(hyp(pulse(t,x,a)))
    b1,b0=split(hyp(pulse(t,y,a)))
    def yes(pr):return left(flip(use(a1,pr)),pa(15,O))
    def no(pr):return left(flip(use(a0,pr)),pa(5,O))
    bound=gens([t,x],intro(pulse(t,x,a),decide(hit,yes,no)))
    def same(i,j):return lambda pr:trans(use(i,pr),flip(use(j,pr)))
    fun=gens([t,x,y],intros([pulse(t,x,a),pulse(t,y,a)],decide(hit,same(a1,b1),same(a0,b0))))
    return total,bound,fun


def pulse(t,v,a):return AND(IF(R(t,a),EQ(v,W.O)),IF(-R(t,a),EQ(v,W.Z)))


def solve(batch,kit,positive=False,depth=7):
    X,k,h,B,m,M,N=vs(1900,7)
    a=V(1930)
    O,Z=W.O,W.Z
    raw=specialize.copy('capacity',R,directory=kit)
    conditions,frame=open_n(at(raw,X,k),3)
    fresh=renamer(([batch/'outer.lk'] if not positive else [])+[kit/'frame.lk'])
    ren=lambda i:i if i in (240,241,242,280,281,282) else fresh(i)
    alpha=lambda i:V(ren(i))
    if not positive:
        request,_,column=attach(batch,ren)
        stats('equivalence')
        rv=[1550,1560,1900,1902,1903,1904,1905,3779]
        compilation=gens(list(map(alpha,rv)),request)
    inner=specialize.copy('frame',lambda j,v:pulse(j,v,a),directory=kit)
    stats('inner')
    def connect(T,column):
        table={}
        def G(t,v):
            hyp0=at(compilation,t,v,X,h,B,m,N,O)
            raw=source(hyp0)
            F=sides(hyp(raw))[1]
            new=dest(hyp0)
            assert raw==iff(bit(O),F)
            i=forward(hyp0,iffproof(bit(O),F,hyp(F),pa(6)))
            d=forward(backward(hyp0,hyp(new)),pa(6))
            table[F,new]=i
            table[new,F]=d
            return new
        t,v,x,y,r,c,d,w=map(alpha,[1550,1560,1570,1571,531,2600,2601,2602])
        read=lambda j,f,z:Ball(j,B,IF(f,z))
        g=G(t,v)
        print('rectangle graph',size(g),flush=True)
        a0=A(t,Bex(v,B,g))
        a1=A(t,read(x,G(t,x),LE(x,mul(N,M))))
        a2=A(t,Ball(x,B,Ball(y,B,chain(G(t,x),G(t,y),EQ(x,y)))))
        a3=read(c,G(Z,c),EQ(c,Z))
        a4=Ball(r,N,read(c,G(suc(r),c),read(d,G(r,d),read(w,column(r,w),EQ(c,add(d,w))))))
        return change(T,conj(a0,a1,a2,a3,a4),table)
    if not positive: standard=column
    def inside(lh,lb,lm,data):
        ample,base,dy,rk,pos,one,limit,span,under=split(data,9)
        pp=pos
        for _ in range(depth):pp=product(pp,pp)
        d=length_bound(k,True)
        s=hyp(LE(M,d))
        l=hyp(LE(N,d))
        boundM=le_le(s,span)
        boundN=le_le(l,span)
        u=squares(k,9)
        pk=lt_le(pos,under)
        p=pk
        for i in range(9):p=product(p,p)
        capone=use(pa(7,u),p)
        fitOne=le_lt(P.scale(squares(h,depth),capone),limit)
        pulse0,pulse1,pulse2=pulse_steps(a)
        t,v,x,y=map(V,[1550,1560,1570,1571])
        valid=hyp(pulse(t,v,a))
        small=le_lt(use(at(pulse1,t,v),valid),one)
        val=Bex(v,B,pulse(t,v,a))
        total=gen(t,unpack(at(pulse0,t),v,lambda proof:give(val,v,cut(proof,small),proof)))
        bounded=gen(t,intro_all([(x,B)],at(pulse1,t,x)))
        single=gen(t,intro_all([(x,B),(y,B)],at(pulse2,t,x,y)))
        basefacts=apply(at(inner,h,B,X,m,M,O),ample,base,dy,rk,one,total,bounded,single,
                        pos,fitOne,boundM)
        if positive:
            entry=at(proj(basefacts,0),M)
            graph=-W.expr[-W.expr[entry.f][2]][2]
            @cache
            def column(index,value):
                return W.sub(W.sub(graph,v,value),a,index)
        else:
            column=standard
        outer=specialize.copy('frame',column,ren,directory=kit)
        stats('outer')
        cols=gen(a,basefacts)
        stats('columns')
        # Frame clipping gives M*1 as the bound for a column.
        x0=alpha(1550)
        x1,x2=alpha(1570),alpha(1571)
        exist,bound,unique,_,_=split(at(cols,x0),5)
        entry=at(exist,M)
        assert entry.f==Bex(v,B,column(x0,v))
        # Change only the existential's bound variable.
        v0=alpha(1560)
        need=Bex(v0,B,column(x0,v0))
        slot=gen(x0,get(entry,v,lambda lt,content:give(need,v,lt,content)))
        bx=hyp(LT(x1,B))
        by=hyp(LT(x2,B))
        seen=hyp(column(x0,x1))
        cap=right(pa(10,M),use(inst(at(bound,M),x1,bx),seen))
        second=gen(x0,intro_all([(x1,B)],intro(seen.f,cap)))
        third=gen(x0,intro_all([(x1,B),(x2,B)],many(at(unique,M),(x1,bx),(x2,by))))
        q=boundM
        for i in range(depth,9):
            old=squares(h,i)
            q=le_le(q,D.factor(pp,old))
            pp=product(pp,pp)
        for _ in range(9):under=mul_le(under,under)
        capM=le_le(q,under)
        fitM=le_lt(P.scale(squares(h,depth),capM),limit)
        full=apply(at(outer,h,B,X,m,N,M),ample,base,dy,rk,one,slot,second,third,
                   pos,fitM,boundN)
        stats('rectangle')
        compact=full if positive else connect(full,column)
        result=gen(M,intro(s.f,pair(cols,gen(N,intro(l.f,compact)))))
        proof=pack(one,result)
        return put(some([(h,k),(B,X),(m,suc(B))],proof.f),[(h,lh),(B,lb),(m,lm)],proof)
    good=wrap_ex(frame,[h,B,m],inside)
    return close([X,k],conditions,good)


if __name__=='__main__':
    from leanless.orbit import packed
    packed.install()
    sys.setrecursionlimit(50000)
    setup(sys.argv[1])
    W.out.name=sys.argv[1]
    fresh={}
    base=W.subst_lemma
    def plain(*args):
        if args not in fresh:fresh[args]=base(*args)
        return fresh[args]
    W.subst_lemma=plain
    P.init()
    th=solve(Path(sys.argv[2]),Path(sys.argv[3]),'positive' in sys.argv,int(sys.argv[4]) if len(sys.argv)>4 else 7)
    print('final',size(th.f),W.total_lines,len(W.expr),flush=True)
    W.finish(th)

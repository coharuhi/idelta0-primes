"""An interval recursion with just one witness and four challenges.
The verification of a whole history is separate from testing a child.
"""
from functools import cache
from common import *
from leanless import tower as t, fastsum as fs
from leanless.orbit import tuplecode as tc
from leanless.tiny import some,every,many,decide


def names(start,count):return [V(i) for i in range(start,start+count)]


@cache
def code(*xs):return suc(tc.encode(list(xs)))


def undo(th,xs,ys,e):
    p,q=tc.encode(xs),tc.encode(ys)
    same=cancel_left(combine(pa(3,W.O,p),e,pa(3,q,W.O)),p,q)
    return tc.decode(th,xs,ys,same)


def monotone(bounds):
    if len(bounds)==1:return bounds[0]
    q=len(bounds)//2
    a,b=monotone(bounds[:q]),monotone(bounds[q:])
    s=plus_bounds(a,b)
    bound,z=D.data(s)
    l=D.times_l(at(D.zgt,z),s)
    hi=D.add_r(s,W.O)
    def zero(eq):
        def collapse(v):
            return trans(lift(flip(eq),lambda u:mul(suc(v),u)),pa(9,suc(v)))
        return same_le(trans(collapse(z),flip(collapse(bound))))
    r=caseZero(bound,zero,lambda p:D.times_r(hi,p))
    return plus_bounds(le_le(l,r),b)


@cache
def read(c,j,y):
    # Literal copy of the digit test in repeated.graph.layer.
    X,Y,k,w,l,z,a,q,_=t.local
    zero,one=W.Z,W.O
    B,b,U=t.B,t.b,t.U
    def rank(n):
        even=Bex(k,suc(X),EQ(add(k,k),X))
        dy=AND(LT(zero,n),Ball(X,suc(n),Ball(Y,suc(n),
              IF(EQ(mul(X,Y),n),IF(LT(one,X),even)))))
        return AND(dy,Bex(w,suc(n),AND(EQ(add(n,w),add(one,mul(B,w))),
                    Bex(l,suc(n),EQ(w,add(mul(b,l),j))))))
    digit=add(mul(B,q),y)
    place=AND(rank(z),Ball(a,z,-rank(a)))
    bounds=AND(-LT(c,mul(z,digit)),LT(c,mul(z,suc(digit))))
    return Bex(z,suc(U),AND(place,Bex(q,suc(c),bounds)))


def unique():
    B=t.B
    c,j,x,y,u,v,q,w=names(7100,8)
    lx,ly,rx,ry=map(hyp,[LT(x,B),LT(y,B),read(c,j,x),read(c,j,y)])
    pb=le_lt(pa(5,x),lx)
    def finish(p,r):
        pu,du=split(p)
        pv,dv=split(r)
        a,na=split(pu)
        b,nb=split(pv)
        def fail(s,h,f,j):
            return absurd(f,inst(h,j,s),EQ(u,v))
        eq=tri(u,v,lambda s:fail(s,nb,a,u),lambda e:e,lambda s:fail(s,na,b,v))
        pos=proj(proj(a,0),0)
        def got(P,R):
            i,k=add(mul(B,q),x),add(mul(B,w),y)
            l,m=split(R)
            left1=left(lift(flip(eq),lambda z:mul(z,k)),l)
            right1=H(lift(flip(eq),lambda z:mul(z,suc(k))),m)
            same=D.compare(pos,i,k,*split(P),left1,right1)
            lo1,hi1=D.under(B,i,pb,q,x,lx,refl(i))
            lo2,hi2=D.under(B,k,pb,w,y,ly,refl(k))
            quot=D.compare(pb,q,w,lo1,hi1,right(flip(same),lo2),L(flip(same),hi2))
            return cancel_left(trans(same,lift(flip(quot),lambda z:add(mul(B,z),y))),x,y)
        return get(du,q,lambda _,P:get(dv,w,lambda _,R:got(P,R)))
    out=get(rx,u,lambda _,p:get(ry,v,lambda _,r:finish(p,r)))
    return gens([c,j,x,y],intros([lx.f,ly.f,rx.f,ry.f],out))


@cache
def row(c,j,x,y):
    return AND(read(c,j,x),read(c,suc(j),y))


@cache
def tape(c):
    j,x,y=names(7060,3)
    lines=Ball(j,t.h,Bex(x,t.B,Bex(y,t.B,row(c,j,x,y))))
    return conj(read(c,W.Z,W.Z),lines,read(c,t.h,t.V0))


@cache
def valid(z):
    q,c=names(7050,2)
    guard=AND(LT(W.Z,t.h),EQ(t.Q,mul(t.h,q)))
    chosen=EQ(z,code(q,t.S,t.T,c,add(t.S,t.Q)))
    witness=Bex(q,suc(t.Q),AND(guard,Bex(c,mul(t.B,t.U),AND(tape(c),chosen))))
    return conj(t.pre,IF(-t.gate,EQ(z,W.Z)),IF(t.gate,witness))


@cache
def bad(z):
    # Here Q,S,T,V0 refer to the challenger.
    s,c,m,j,x,y=names(7070,6)
    return some([(s,z),(c,z),(m,z),(j,t.h),(x,t.B),(y,t.B)],
        conj(EQ(z,code(t.Q,s,t.T,c,m)),EQ(t.S,add(s,mul(j,t.Q))),
             row(c,j,x,y),-EQ(y,add(x,t.V0))))


@cache
def cap():
    return suc(code(t.Q,t.S,t.T,mul(t.B,t.U),add(t.S,t.Q)))


def body(z,child):
    return every([(t.Q,z),(t.S,z),(t.T,z),(t.V0,t.B)],IF(bad(z),-child))


def up(child):
    z=V(7040)
    return Bex(z,cap(),AND(valid(z),body(z,child)))


@cache
def declared(z,q):
    fields=names(7091,4)
    f=EQ(z,code(q,*fields))
    for x in reversed(fields):f=E(x,f)
    return f


def condition(z,b):
    q=V(7090)
    return A(q,IF(declared(z,q),LE(q,b)))


def prepare():
    global BELOW,INJECT,UNIQUE
    BELOW,INJECT=tc.algebra()
    UNIQUE=unique()


def none(eq):
    # A packed tuple is positive.
    z,h=D.data(eq)
    p=at(D.zgt,W.expr[h][1])
    return L(eq,p),pa(15,h)


def laws():
    z,b=V(7040),V(7129)
    outer=hyp(valid(z))
    p,no,yes=split(outer,3)
    kw=names(7090,5)
    key=hyp(EQ(z,code(*kw)))
    q,c=names(7140,2)
    def produce(steady):
        guard=LE(t.Q,b if steady else mul(t.h,b))
        limit=hyp(guard)
        def got(f,r):
            pos,eq=split(f)
            raw=left(eq,limit)
            little=le_le(D.factor(pos,q),raw) if steady else cancel_times(pos,raw)
            def match(_,v):
                enc=proj(v,1)
                vals=[q,t.S,t.T,c,add(t.S,t.Q)]
                change=undo(INJECT,vals,kw,trans(flip(enc),key))[0]
                return left(change,little)
            return get(r,c,match)
        def on(m):return get(use(yes,m),q,lambda _,f:got(*split(f)))
        def otherwise(m):return absurd(*none(trans(flip(use(no,m)),key)),LE(kw[0],b))
        out=decide(t.gate,on,otherwise)
        rec=hyp(declared(z,kw[0]))
        def expose(f,items):
            if not items:return cut(f,out)
            return unpack(f,items[0],lambda y:expose(y,items[1:]))
        result=gen(kw[0],intro(rec.f,expose(rec,kw[1:])))
        assert result.f==condition(z,b)
        return gen(b,intros([outer.f,guard],result))
    iv=hyp(condition(z,b))
    a=hyp(bad(z))
    s,c2,m,j,x,y=names(7150,6)
    def infer(*ps):
        stamped=proj(ps[-1],0)
        def seal(f,items):
            if not items:
                assert f==stamped.f
                return stamped
            _,x,y=W.expr[f]
            return choose(f,items[0],seal(W.sub(y,x,items[0]),items[1:]))
        return use(at(iv,t.Q),seal(declared(z,t.Q),[s,t.T,c2,m]))
    step=wrap_ex(a,[s,c2,m,j,x,y],infer)
    assert step.f==LE(t.Q,b)
    return (produce(False),produce(True),gen(b,intros([a.f,iv.f],step)))


def empty(small):
    d=hyp(-t.gate)
    v=valid(W.Z)
    last=-W.expr[-(-W.expr[-v][2])][2]
    off=pack(intro(d.f,small),intro(d.f,refl(W.Z)),
             intro(t.gate,absurd(d,hyp(t.gate),W.expr[last][2])))
    assert off.f==v
    return off


def absent(child):
    fail=hyp(bad(W.Z))
    def missing(*ps):return absurd(*none(proj(ps[-1],0)),-child)
    out=wrap_ex(fail,names(7150,6),missing)
    return intro_all([(t.Q,W.Z),(t.S,W.Z),(t.T,W.Z),(t.V0,t.B)],intro(fail.f,out))


def zero(child,small):
    limit=at(D.zgt,W.expr[cap()][1])
    return give(up(child),W.Z,limit,pair(empty(small),absent(child)))


def start():
    d=hyp(-t.gate)
    u=up(t.small)
    f=hyp(u)
    short=get(f,V(7040),lambda _,p:use(proj(proj(p,0),0),d))
    bias=hyp(t.small)
    # The return of zero() has d in its context through the empty case.
    other=zero(t.small,bias)
    assert other.ctx=={d.f,bias.f}
    return short.n,other.n


def raise_pair(u,v,refs,bound,lemmas,steady=False):
    a,b,c=lemmas
    z=V(7040)
    condition0=condition(z,bound)
    topguard=LE(t.Q,bound if steady else mul(t.h,bound))
    controls={valid(z):(topguard,t.exchange(b if steady else a,bound,valid(z),topguard,condition0)),
              bad(z):(condition0,t.exchange(c,bound,bad(z),condition0,LE(t.Q,bound)))}
    def push(f,g):
        if (f,g)==(u,v):return refs,LE(t.Q,bound)
        if (f,g)==(-u,-v):return refs[::-1],LE(t.Q,bound)
        if f<0:
            (x,y),d=push(-f,-g)
            return (y,x),d
        op,i,j=W.expr[f]
        _,k,l=W.expr[g]
        if op=='E':
            (x,y),d=push(j,l)
            x=W.line('all',W.line('ex',x,i,l,i),i,-j,i)
            y=W.line('all',W.line('ex',y,i,j,i),i,-l,i)
            return (x,y),d
        assert op=='|' and i==k and j!=l
        (x,y),d=push(j,l)
        if -i in controls:
            new,via=controls[-i]
            share=W.line('w',identity(-i),-new)
            def change(ref,left,right):
                lifted=W.line('cut',via,ref,d)
                return W.line('or',W.line('and',W.line('w',share,left),lifted,-i,-right),i,left)
            return (change(x,l,j),change(y,j,l)),new
        # Move the shared disjunct after the conjunction inference.
        # The weakened atomic identity is common to both directions.
        common=W.line('w',identity(i),-d)
        def widen(ref,left,right):
            joined=W.line('and',W.line('w',common,right),W.line('w',ref,i),-i,-left)
            return W.line('or',joined,i,right)
        return (widen(x,j,l),widen(y,l,j)),d
    out=up(u)
    (one,two),dg=push(out,up(v))
    assert dg==topguard
    if steady:return one,two
    nextb,steps=t.normalized(bound)
    return out,nextb,(t.convert(one,steps),t.convert(two,steps))


def axes():return [t.Q,t.S,t.T,t.V0]


def specialize(f,*args):
    for x,a in zip(axes(),args):f=W.sub(f,x,a)
    return f


def cons(f):
    _,_,g=W.expr[f]
    return -W.expr[-g][2]


def part(f,i):return -W.expr[-f][1+i]


def exists(f,xs,p):
    todo=[]
    for x,lt in xs:
        todo.append((f,x,lt))
        _,u,g=W.expr[f]
        f=W.sub(-W.expr[-g][2],u,x)
    assert p.f==f,(show(p.f),show(f))
    for f,x,lt in reversed(todo):p=give(f,x,lt,p)
    return p


def take(p,n=2):
    if n==1:return (p,)
    l,r=split(p)
    return (l,*take(r,n-1))


def flatten(old,c,v):
    # Erase the local tests and retain the actual tape with its readings.
    a,b,d=split(old,3)
    j,x,y=names(7060,3)
    lj=hyp(LT(j,t.h))
    target=part(part(W.sub(tape(c),t.V0,v),1),0)
    _,_,body0=W.expr[-target]
    ex=W.expr[-body0][2]
    def keep(lx,ly,f):
        q,r,_=split(f,3)
        return exists(ex,[(x,lx),(y,ly)],pair(q,r))
    pr=wrap_ex(inst(b,j,lj),[x,y],keep)
    fixed=gen(j,intro(lj.f,pr))
    assert fixed.f==target
    return pack(a,fixed,d)


def exclude(xs,q,c,readings,child):
    Q,S,T,v=xs
    H,I,L,u=axes()
    tag=[q,S,T,c,add(S,Q)]
    z=code(*tag)
    challenger=hyp(bad(z))
    lv=hyp(LT(u,t.B))
    hit=hyp(child)
    lines=proj(proj(readings,1),0)
    s,c2,m,j,x,y,X,Y=names(7160,8)
    def end(_,__,___,lj,lx,ly,props):
        eq,off,pair2,wrong=split(props,4)
        lq,ls,lt,lc,_=undo(INJECT,tag,[H,s,L,c2,m],eq)
        read1,read2=split(rw(flip(lc),lambda d:row(d,j,x,y),pair2))
        a=add(S,mul(j,q))
        off1=combine(off,lift(flip(ls),lambda i:add(i,mul(j,H))),
                     lift(flip(lq),lambda i:add(S,mul(j,i))))
        s1=rw(flip(lq),lambda k:specialize(child,k,I,L,u),hit)
        s2=rw(off1,lambda k:specialize(child,q,k,L,u),s1)
        s3=rw(flip(lt),lambda k:specialize(child,q,a,k,u),s2)
        def local(bx,by,data):
            rx,ry,step=split(data,3)
            e=apply(at(UNIQUE,c,j,X,x),bx,lx,rx,read1)
            f=apply(at(UNIQUE,c,suc(j),Y,y),by,ly,ry,read2)
            move=inst(step,u,lv)
            source=-W.expr[move.f][1]
            named=fs.named(child,q,a,T,u)
            witness=give(source,a,at(D.gt,a),pair(refl(a),fs.enter(named,s3,4)))
            true=use(move,witness)
            fixed=trans(flip(f),trans(true,lift(e,lambda k:add(k,u))))
            return prove_by_contra(child,fixed,wrong)
        return wrap_ex(inst(lines,j,lj),[X,Y],local)
    ans=wrap_ex(challenger,[s,c2,m,j,x,y],end)
    final=intro_all([(H,z),(I,z),(L,z),(u,t.B)],intro(challenger.f,ans))
    assert final.f==body(z,child)
    return final


def forward(xs,child):
    Q,S,T,v=xs
    old=specialize(t.up(child),*xs)
    new=specialize(up(child),*xs)
    q,c=names(7170,2)
    pre,wet=split(hyp(old))
    gate=LT(W.O,Q)
    def off(d):
        # The all-zero record disables every challenge.
        ver=specialize(valid(W.Z),*xs)
        yes=part(part(ver,1),1)
        good=pack(pre,intro(d.f,refl(W.Z)),
                  intro(gate,absurd(d,hyp(gate),W.expr[yes][2])))
        assert good.f==ver
        lim=specialize(cap(),*xs)
        return give(new,W.Z,at(D.zgt,W.expr[lim][1]),pair(good,absent(child)))
    def on(g):
        def step(lq,info):
            rule,packet=split(info)
            def got(lc,r):
                z=code(q,S,T,c,add(S,Q))
                bounds=[D.from_succ(q,Q,lq),pa(15,S),pa(15,T),weak_lt(lc),pa(15,add(S,Q))]
                small=D.bounded_succ(D.add_r(monotone(bounds),W.O))
                ver=specialize(valid(z),*xs)
                on=part(part(ver,1),1)
                eq0=part(part(ver,1),0)
                data=W.expr[on][2]
                tape0=flatten(r,c,v)
                proof=exists(part(
                    W.sub(cons(data),W.expr[data][1],q),1),[(c,lc)],pair(tape0,refl(z)))
                request=give(data,q,lq,pair(rule,proof))
                valid0=pack(pre,intro(-gate,absurd(g,hyp(-gate),W.expr[eq0][2])),intro(gate,request))
                return give(new,z,small,pair(valid0,exclude(xs,q,c,r,child)))
            return get(use(proj(packet,0),at(D.gt,t.h)),c,got)
        return get(use(wet,g),q,step)
    return intro(old,decide(gate,on,off))


def payload(ex,witness):
    return W.sub(cons(ex),W.expr[ex][1],witness)


def bulk(xs,q,c,gate,rule,readings,check,old,child):
    Q,S,T,v=xs
    pos,e=split(rule)
    arr=[q,S,T,c,add(S,Q)]
    z=code(*arr)
    lq,ls,lt,lc,lm=tc.bounds(BELOW,arr)
    start,lines,end=split(readings,3)
    x,y,a=names(7180,3)
    j,u=t.bank[1],t.V0
    high=hyp(LT(j,t.h))
    here=inst(lines,j,high)
    offset=add(S,mul(j,q))
    def zero(eq):
        def atzero(b):
            return trans(lift(flip(eq),lambda p:mul(b,p)),pa(9,b))
        return same_le(trans(atzero(j),flip(atzero(t.h))))
    size=caseZero(q,zero,lambda p:D.times_r(weak_lt(high),p))
    lo=le_lt(D.plus_l(S,right(flip(e),size)),lm)
    wanted=part(part(old,1),0)
    ex=-W.expr[-wanted][2]
    ex=W.sub(W.expr[ex][2],W.expr[-wanted][1],j)
    def local(lx,ly,reads):
        step=part(part(payload(payload(ex,x),y),1),1)
        active=hyp(LT(u,t.B))
        formula=W.sub(-W.expr[-step][2],W.expr[-step][1],u)
        antecedent=-W.expr[W.expr[formula][2]][1]
        source=hyp(antecedent)
        def receive(_,info):
            same,alias=split(info)
            inner=fs.leave(alias,4)
            return rw(same,lambda s:specialize(child,q,s,T,u),inner)
        actual=get(source,a,receive)
        badtest=many(check,(q,lq),(offset,lo),(T,lt),(u,active))
        wrong=hyp(-EQ(y,add(x,u)))
        evidence=exists(-W.expr[badtest.f][1],
            [(S,ls),(c,lc),(add(S,Q),lm),(j,high),(x,lx),(y,ly)],
            pack(refl(z),refl(offset),reads,wrong))
        out=prove_by_contra(wrong.f,actual,use(badtest,evidence))
        validstep=gen(u,intro(active.f,intro(source.f,out)))
        assert validstep.f==step
        return exists(ex,[(x,lx),(y,ly)],pack(*split(reads),validstep))
    proof=wrap_ex(here,[x,y],local)
    result=pack(start,gen(j,intro(high.f,proof)),end)
    assert result.f==old
    return result


def backward(xs,child):
    from leanless.tiny import ors
    Q,S,T,v=xs
    old=specialize(t.up(child),*xs)
    new=specialize(up(child),*xs)
    q,c,z=names(7190,3)
    gate=hyp(LT(W.O,Q))
    data=W.expr[part(old,1)][2]
    def record(_,facts):
        good,safe=split(facts)
        pre,no,yes=split(good,3)
        def obtain(lq,extra):
            rule,rest=split(extra)
            packet=part(payload(data,q),1)
            existsc=W.expr[part(packet,0)][2]
            def readin(lc,proof):
                checks,eq=split(proof)
                guard=rw(eq,lambda s:body(s,child),safe)
                contents=bulk(xs,q,c,gate,rule,checks,guard,payload(existsc,c),child)
                ok=at(D.gt,t.h)
                witness=give(existsc,c,lc,contents)
                tape0=pair(intro(ok.f,witness),ors(ok,EQ(v,W.Z)))
                return give(data,q,lq,pair(rule,tape0))
            return get(rest,c,readin)
        return pair(pre,intro(gate.f,get(use(yes,gate),q,obtain)))
    return intro(new,get(hyp(new),z,record))

def conclude(chi,psi,bound,refs,lemmas):
    d=LE(t.Q,bound)
    guarded=AND(d,psi)
    def join(a,b,f):return W.line('c',W.line('cut',a,b,f),-d)
    idem=join(refs[1],refs[0],chi)
    out=W.line('or',W.line('w',idem,-d),-d,-psi)
    back=W.line('and',W.line('w',identity(d),-psi),idem,d,psi)
    W.identities[abs(guarded)]=W.line('or',back,-d,-psi)
    global last_identity
    last_identity=(abs(guarded),W.identities[abs(guarded)])
    a,b=raise_pair(guarded,psi,(out,back),bound,lemmas,steady=True)
    child=up(guarded)
    one=join(join(a,refs[0],chi),back,psi)
    two=join(join(out,refs[1],psi),b,chi)
    expected,size,(first,second)=raise_pair(child,guarded,(one,two),bound,lemmas)
    xs=names(7200,4)
    firstproof=at(gens(xs,forward(xs,child)),*axes())
    lastproof=at(gens(xs,backward(xs,child)),*axes())
    top=t.up(child)
    toward=use(firstproof,hyp(top))
    away=use(lastproof,hyp(expected))
    assert toward.f==expected and away.f==top
    links=(W.line('cut',toward.n,first,expected),W.line('cut',second,away.n,expected))
    return top,child,size,links


def build(n,checkpoint=0):
    global BELOW,INJECT,UNIQUE
    if n<4:return t.build(n,checkpoint)
    prepare()
    u,v=up(t.small),t.small
    bound=t.O
    lemmas=laws()
    refs=start()
    for k in range(1,n-1):
        save=u
        u,bound,refs=raise_pair(u,v,refs,bound,lemmas)
        v=save
        if checkpoint and k%checkpoint==0:
            print('record',k,'inferences',W.total_lines,'symbols',len(W.expr),flush=True)
            fixed=(BELOW,INJECT,UNIQUE,D.pred,D.last,D.gt,D.zgt,D.DISC,D.div)
            keep=[*lemmas,*fixed,t.fact(u,refs[0]),t.fact(v,refs[1])]
            a,b,c,BELOW,INJECT,UNIQUE,D.pred,D.last,D.gt,D.zgt,D.DISC,D.div,x,y=W.checkpoint(keep,[t.pre])
            refs=x.n,y.n
            lemmas=(a,b,c)
            W.sub.cache_clear()
            W.subst_lemma.cache_clear()
    return conclude(u,v,bound,refs,lemmas)


def test(path):
    t.init(path,R)
    for key in ['h','B','U','b','K','N','params','Q','S','T','V0','q','a','w','aliases','Z','O']:
        setattr(fs,key,getattr(t,key))
    prepare()
    xs,ys=names(7110,5),names(7120,5)
    ps=[hyp(LE(x,y)) for x,y in zip(xs,ys)]
    ans=gens(xs+ys,intros([p.f for p in ps],monotone(ps)))
    match=hyp(EQ(code(*xs),code(*ys)))
    back=gens(xs+ys,intro(match.f,pack(*undo(INJECT,xs,ys,match))))
    values=names(7200,4)
    prove=gens(values,pair(forward(values,t.small),backward(values,t.small)))
    lemmas=laws()
    a,b=start()
    x,h,(k,l)=raise_pair(up(t.small),t.small,(a,b),W.O,lemmas)
    left1=Fact(t.small,frozenset([-t.gate,up(t.small)]),a)
    e=Fact(up(t.small),frozenset([LE(t.Q,h),x]),k)
    g=Fact(x,frozenset([LE(t.Q,h),up(t.small)]),l)
    final=intro(LE(t.Q,h),pair(intro(x,e),intro(up(t.small),g)))
    return gens([*t.params,t.Q,t.S,t.T,t.V0,V(7040)],pack(UNIQUE,ans,back,*lemmas,final,prove))


if __name__=='__main__':
    import sys
    from leanless.orbit import packed
    packed.install()
    if len(sys.argv)==2:p=test(sys.argv[1])
    else:
        depth=int(sys.argv[2])
        t.init(sys.argv[1],R)
        for key in ["h","B","U","b","K","N","params","Q","S","T","V0","q","a","w","aliases","Z","O"]:
            setattr(fs,key,getattr(t,key))
        fs.build=build
        fs.weight=R
        p=fs.close(*fs.sum_proof(depth),depth)
    W.out.name=sys.argv[1]
    W.finish(p)

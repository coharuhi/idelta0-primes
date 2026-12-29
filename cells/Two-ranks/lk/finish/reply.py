"""An ordinary LK proof with one response per disputed interval.
A position is a proposed history. A move points to a failing row and
supplies a locally valid history of the discrepant subproblem. Reuse
the previous truth test negatively, once, on the new position.
"""
from functools import cache
from common import *
from leanless.orbit import tape as a
from leanless.orbit.tape import t,fs,tc,axes,part,cons,code,specialize,names
from leanless.tiny import some,every,many


from leanless.tiny import ors,decide


def inbound(z):
    return [(t.Q,z),(t.S,z),(t.T,z),(t.V0,t.B)]


@cache
def oldlimit(z):
    return specialize(a.cap(),z,z,z,t.V0)


def ceiling(z):
    return suc(code(z,z,z,t.B,W.O))


def limit(z):
    return add(oldlimit(z),ceiling(z))


def tag(bit,args=None):
    s,r,v=axes()[1:] if args is None else args
    return [W.Z,s,r,v,W.O if bit else W.Z]


def field(z,bit):
    return EQ(z,code(*tag(bit)))


def ordinary(z):
    return AND(LT(W.Z,t.Q),a.bad(z))


def norm(z,c):
    return every(inbound(z),conj(IF(ordinary(z),-c),IF(field(z,0),t.small),IF(field(z,1),-t.small)))


def carry(x):
    return a.part(a.valid(x),1)


def critical(x):
    # Both non-seed clauses of valid. In the first branch gate is true.
    # Dropping the first of these two clauses is an optional optimization.
    return conj(t.gate,LT(x,a.cap()),carry(x))


def alternatives(z,x):
    return [AND(ordinary(z),OR(critical(x),AND(-t.gate,field(x,0)))),
            AND(field(z,0),field(x,1)),AND(field(z,1),field(x,0))]


@cache
def edge(z,x):
    g,h,k=alternatives(z,x)
    return some(inbound(z),OR(g,OR(h,k)))


def inj(z,x,i,p):
    g,h,k=alternatives(z,x)
    assert p.f==(g,h,k)[i]
    if i==0:return ors(p,OR(h,k))
    return ors(ors(p,k if i==1 else h,i==1),g,False)


def byor(p,f,g):
    _,l,r=W.expr[p.f]
    return cases(p,f(hyp(l)),g(hyp(r)))


def three(p,f,g,h):
    return byor(p,f,lambda e:byor(e,g,h))


def realvalid(x,g,tail):
    return pair(intro(-t.gate,absurd(g,hyp(-t.gate),t.small)),tail)


def play(z,x,f):
    return Ball(x,limit(z),IF(edge(z,x),-f))


def answer(x,f):
    return Bex(x,a.cap(),AND(a.valid(x),f))


def room(z,ls):
    lq,ls,lt=map(weak_lt,ls[:3])
    raw=D.add_r(D.add_r(a.monotone([lq,ls,lt,pa(15,mul(t.B,t.U)),
            plus_bounds(ls,lq)]),W.O),W.O)
    return le_le(raw,D.in_sum(oldlimit(z),ceiling(z)))


def fits(z,ls,bit):
    rest=[weak_lt(p) for p in ls[1:]]
    last=pa(15,W.O) if bit else pa(5,W.O)
    upper=a.monotone([pa(5,z),*rest,last])
    lim=D.bounded_succ(D.add_r(upper,W.O))
    return lt_le(lim,right(pa(3,ceiling(z),oldlimit(z)),D.in_sum(ceiling(z),oldlimit(z))))


def known(z,key,xs,b):
    # z=code(xs) implies every declared arity is at most b if xs[0]<=b.
    kw=names(7090,5)
    def visit(p,rest):
        if not rest:
            shared=trans(flip(key),p)
            same=a.undo(a.INJECT,xs,kw,shared)[0]
            return left(same,pa(5,b))
        return unpack(p,rest[0],lambda u:visit(u,rest[1:]))
    f=a.declared(z,kw[0])
    out=gen(kw[0],intro(f,visit(hyp(f),kw[1:])))
    assert out.f==a.condition(z,b)
    return out


def zero_condition(z,b):
    kw=names(7090,5)
    f=a.declared(z,kw[0])
    def visit(p,rest):
        if not rest:return absurd(*a.none(p),LE(kw[0],b))
        return unpack(p,rest[0],lambda u:visit(u,rest[1:]))
    assert z==W.Z
    return gen(kw[0],intro(f,visit(hyp(f),kw[1:])))


def cutin(x,c,domain,bottom):
    # Close a fresh variable by the trivial equality x=c, for a conclusion
    # not containing x. Keeps a term c with S,T,v out of bound-variable scopes.
    name=EQ(x,c)
    test=E(x,name)
    assert name in bottom.ctx
    return unpack(choose(test,c,refl(c)),x,lambda eq:bottom)


def down(z,x,f,b,path):
    # path proves under D(zero rank) the equivalence of f with the base.
    root=norm(x,t.small)
    if path is None:
        assert f==root
        return lambda p,eq:p,lambda p,eq:p
    d=a.condition(x,W.Z)
    first,second=path
    assert first.ctx=={d,f} and first.f==root
    assert second.ctx=={d,root} and second.f==f
    def move(p,eq,step):
        return cut(p,cut(known(x,eq,tag(b),W.Z),step))
    return lambda p,eq:move(p,eq,first),lambda p,eq:move(p,eq,second)


def terminal(x,bit,f,path):
    # x=tag and v<B give f exactly when the signed seed holds.
    eq=hyp(field(x,bit))
    lv=hyp(LT(t.V0,t.B))
    cs=tag(bit)
    goal=-t.small if bit else t.small
    unpack_x,pack_x=down(None,x,f,bit,path)
    base=unpack_x(hyp(f),eq)
    bounds=[H(flip(eq),p) for p in tc.bounds(a.BELOW,cs)[:3]]+[lv]
    read=many(base,*zip([W.Z,*axes()[1:]],bounds))
    forward=use(split(read,3)[1+bit],eq)
    assert forward.f==goal
    # In the opposite direction use fresh external names throughout.
    ss,tt,vv=us=names(7370,3)
    outer=tag(bit,us)
    edge0=hyp(EQ(x,code(*outer)))
    seed=specialize(t.small,W.Z,*us)
    start=hyp(-seed if bit else seed)
    zero=known(x,edge0,outer,W.Z)
    into=at(a.laws()[-1],W.Z)
    if x!=V(7040):into=at(gen(V(7040),into),x)
    o=hyp(ordinary(x))
    out=absurd(proj(o,0),apply(into,proj(o,1),zero),-t.small)
    def clause(j):
        e=hyp(field(x,j))
        key=trans(flip(edge0),e)
        _,s,r,v,b=a.undo(a.INJECT,outer,tag(j),key)
        if bit!=j:
            wrong=flip(b) if bit else b
            return absurd(H(flip(wrong),pa(6)),pa(15,W.Z),-t.small if j else t.small)
        sign=lambda y:-y if j else y
        old=rw(s,lambda i:sign(specialize(t.small,W.Z,i,tt,vv)),start)
        old=rw(r,lambda i:sign(specialize(t.small,W.Z,t.S,i,vv)),old)
        return rw(v,lambda i:sign(specialize(t.small,W.Z,t.S,t.T,i)),old)
    p=intro_all(inbound(x),pack(intro(o.f,out),*[intro(field(x,j),clause(j)) for j in [0,1]]))
    assert p.f==norm(x,t.small)
    result=apply(at(gens(us,intros([edge0.f,start.f],p)),*axes()[1:]),eq,hyp(goal))
    reverse=pack_x(result,eq)
    assert reverse.f==f
    return forward,reverse


def atzero(x,f,path):
    hit=hyp(ordinary(W.Z))
    deny=absurd(proj(hit,0),apply(at(gen(V(7040),at(a.laws()[-1],W.Z)),W.Z),
                         proj(hit,1),zero_condition(W.Z,W.Z)),-t.small)
    def tagbad(j):
        return intro(field(W.Z,j),absurd(*a.none(hyp(field(W.Z,j))),-t.small if j else t.small))
    ans=intro_all(inbound(W.Z),pack(intro(hit.f,deny),tagbad(0),tagbad(1)))
    if path is not None:
        # Terminal proof is only needed for a single point with code 0.
        step=path[1]
        one=at(gen(x,intros([a.condition(x,W.Z),ans0(x)],step)),W.Z)
        ans=apply(one,zero_condition(W.Z,W.Z),ans)
    assert ans.f==W.sub(f,x,W.Z)
    return ans


def ans0(x):return norm(x,t.small)


def unroll(z,x,f,path):
    real=play(z,x,f)
    c=answer(x,f)
    want=norm(z,c)
    ps=[hyp(LT(*p)) for p in inbound(z)]
    lvl=ps[-1]
    direct=[terminal(x,i,f,path) for i in [0,1]]
    def launch(bounds,move):
        e=a.exists(edge(z,x),list(zip(axes(),ps)),move)
        return use(inst(hyp(real),x,bounds),e)
    def finished(bit,move):
        eq=hyp(field(x,bit))
        success=cut(lvl,direct[bit][1])
        bounds=L(flip(eq),fits(z,ps,bit))
        negative=launch(bounds,move)
        yes=t.small if not bit else -t.small
        q=prove_by_contra(yes,success,negative)
        return cutin(x,code(*tag(bit)),None,q)
    violated=hyp(ordinary(z))
    def handle(ix,child):
        ok,passed=split(child)
        def large(g):
            take=pack(g,ix,proj(ok,1))
            nxt=inj(z,x,0,pair(violated,ors(take,AND(-t.gate,field(x,0)))))
            return prove_by_contra(c,passed,launch(lt_le(ix,room(z,ps)),nxt))
        def small(ng):
            seed=use(proj(ok,0),ng)
            r=ors(pair(ng,hyp(field(x,0))),critical(x),False)
            off=finished(0,inj(z,x,0,pair(violated,r)))
            return absurd(seed,off,-c)
        return decide(t.gate,large,small)
    # Derive not-c from the contradiction inside the existential.
    q=get(hyp(c),x,handle)
    q=prove_by_contra(c,hyp(c),q)
    def tagcase(bit):
        key=hyp(field(z,bit))
        move=inj(z,x,bit+1,pair(key,hyp(field(x,1-bit))))
        return intro(key.f,finished(1-bit,move))
    to=intro_all(inbound(z),pack(intro(violated.f,q),tagcase(0),tagcase(1)))
    assert to.f==want and to.ctx=={real},[show(e) for e in to.ctx]
    goodzero=atzero(x,f,path)
    def block(lq,ls,lt,lv,props):
        info=many(hyp(want),*zip(axes(),(lq,ls,lt,lv)))
        yes,tc0,tc1=split(info,3)
        def main(rule):
            source,option=split(rule)
            ng=use(yes,source)
            def big(ch):
                gate,ix,tail=split(ch,3)
                ok=realvalid(x,gate,tail)
                result=give(c,x,ix,pair(ok,hyp(f)))
                return prove_by_contra(f,result,ng)
            def done(ch):
                stop,eq=split(ch)
                seed=cut(lv,cut(eq,direct[0][0]))
                ok=a.empty(seed)
                ok=cut(stop,ok)
                result=give(c,W.Z,at(D.zgt,W.expr[a.cap()][1]),pair(ok,goodzero))
                return prove_by_contra(f,result,ng)
            return byor(option,big,done)
        def tagged(j,p):
            key,eq=split(p)
            base=use(tc0 if j==0 else tc1,key)
            result=cut(lv,cut(eq,direct[1-j][0]))
            return prove_by_contra(f,base,result)
        return three(props,main,lambda p:tagged(0,p),lambda p:tagged(1,p))
    blockproof=wrap_ex(hyp(edge(z,x)),axes(),block)
    back=gen(x,intro(LT(x,limit(z)),intro(edge(z,x),blockproof)))
    assert back.f==real and back.ctx=={want}
    return to,back


def endgames(z=None,x=None):
    if z is None:z=V(7046)
    if x is None:x=V(7040)
    h0=ans0(z)
    pre=ans0(x)
    c=answer(x,pre)
    D0=a.condition(z,W.O)
    to,back=unroll(z,x,pre,None)
    guard=LE(t.Q,W.O)
    no=hyp(guard)
    yes=get(hyp(c),x,lambda _,s:use(proj(proj(s,0),0),no))
    small=hyp(t.small)
    fwd=give(c,W.Z,at(D.zgt,W.expr[a.cap()][1]),pair(a.empty(small),atzero(x,pre,None)))
    miss=hyp(ordinary(z))
    fall=at(a.laws()[-1],W.O)
    if z!=V(7040):fall=at(gen(V(7040),fall),z)
    short=apply(fall,proj(miss,1),hyp(D0))
    def challenge(pr,goal,proof):
        u,v,w=split(many(pr,*[(a,hyp(LT(a,b))) for a,b in inbound(z)]),3)
        use_case=use(u,miss)
        refute=prove_by_contra(goal,cut(short,proof),use_case)
        return intro_all(inbound(z),pack(intro(miss.f,refute),v,w))
    one=challenge(to,t.small,fwd)
    two=cut(challenge(hyp(h0),c,yes),back)
    assert one.ctx=={D0,back.f} and one.f==h0
    assert two.ctx=={D0,h0} and two.f==back.f
    return z,back.f,h0,(one.n,two.n)


def shift_law(z,x,inner,lower,steady=False):
    r=V(7310)
    # Edge(z,x), D(z,h*r) imply D(x,r).
    d=a.condition(z,r if steady else mul(t.h,r))
    use_inner=at(inner,r if steady else mul(t.h,r))
    pull=at(lower,r)
    f=V(7040)
    if z!=f:use_inner=at(gen(f,use_inner),z)
    if x!=f:pull=at(gen(f,pull),x)
    def step(_,__,___,____,info):
        def main(rule):
            pos,option=split(rule)
            qsmall=apply(use_inner,proj(pos,1),hyp(d))
            def large(ch):
                gate,_,carryx=split(ch,3)
                return apply(pull,realvalid(x,gate,carryx),qsmall)
            return byor(option,large,lambda c:known(x,proj(c,1),tag(0),r))
        return three(info,main,lambda p:known(x,proj(p,1),tag(1),r),
                               lambda p:known(x,proj(p,1),tag(0),r))
    out=wrap_ex(hyp(edge(z,x)),axes(),step)
    assert out.f==a.condition(x,r)
    return gen(r,intros([edge(z,x),d],out))

def transfer(z,raw,norm,steps):
    # D(z,norm) -> D(z,raw), by moving associativities inside the comparison.
    if not steps:return identity(a.condition(z,raw))
    q=V(7090)
    decl=a.declared(z,q)
    ref=identity(LT(raw,q))
    for k,r in steps:
        v=V(36)
        src=mul(k,mul(k,r))
        dst=mul(mul(k,k),r)
        ar=pa(11,k,k,r)
        eq=W.line('eq',v,dst,src,-LT(v,q))
        ref=W.line('cut',ref,W.line('cut',ar.n,eq,ar.f),LT(src,q))
    left=W.line('w',identity(decl),LE(q,raw))
    right=W.line('w',ref,-decl)
    join=W.line('and',left,right,decl,LT(norm,q))
    inner=W.line('or',join,-decl,LE(q,raw))
    e=W.line('ex',inner,q,-IF(decl,LE(q,norm)),q)
    return W.line('all',e,q,IF(decl,LE(q,raw)),q)


def plug(lemma,bound,z,x,raw,norm,steps):
    # Specialize the arithmetic once for both directions.
    _,r,neg=W.expr[-lemma.f]
    f=edge(z,x)
    g=a.condition(z,raw)
    gx=a.condition(z,norm)
    k=a.condition(x,bound)
    hd=W.line('w',transfer(z,raw,norm,steps),k)
    tail=W.line('w',identity(k),-gx)
    inner=W.line('and',hd,tail,g,-k)
    outer=W.line('and',W.line('w',W.line('w',identity(f),-gx),k),
                 W.line('w',inner,-f),f,-IF(g,k))
    return W.line('cut',lemma.n,W.line('ex',outer,r,neg,bound),lemma.f)


def moved(z,x,binder,f):
    return play(z,binder,W.sub(f,x,binder))


def lift_move(z,x,i,j,u,v,refs,bound,lemma,steady=False):
    # One round reverses the order. The new binders i,j can differ.
    raw=bound if steady else mul(t.h,bound)
    norm,assoc=(bound,[]) if steady else t.normalized(bound)
    d=a.condition(z,norm)
    e=edge(z,x)
    l=LT(x,limit(z))
    via=plug(lemma,bound,z,x,raw,norm,assoc)
    base=W.line('w',identity(e),-d)
    side=W.line('w',identity(l),-d)
    def advance(i,j,u,v,ref):
        n=W.line('cut',via,ref,a.condition(x,bound))
        n=W.line('and',W.line('w',base,-v),n,e,u)
        n=W.line('or',n,-e,-v)
        n=W.line('and',W.line('w',side,IF(e,-v)),W.line('w',n,-l),l,-IF(e,-u))
        n=W.line('or',n,-l,IF(e,-v))
        left=moved(z,x,i,u)
        right=moved(z,x,j,v)
        n=W.line('ex',n,i,W.expr[-left][2],x)
        return W.line('all',n,j,-W.expr[-right][2],x)
    p=advance(i,j,u,v,refs[1])
    q=advance(j,i,v,u,refs[0])
    return z,moved(z,x,i,u),moved(z,x,j,v),(p,q),norm


def binder(n):
    if n==1:return V(7040)
    return V(7041+(n&1))


def base_laws():
    grow,hold,into=a.laws()
    z,x=V(7047),V(7046)
    return shift_law(z,x,into,grow),shift_law(x,z,into,grow),grow


def progress(k,previous,laws,z=None):
    x,u,v,refs,bound=previous
    if z is None:z=V(7046+((k+1)%2))
    t0=V(7046+((k+1)%2))
    law=laws[k%2]
    if z!=t0:law=at(gen(t0,law),z)
    return lift_move(z,x,binder(k),binder(k-1),u,v,refs,bound,law)


def warmup(n,checkpoint):
    previous=(*endgames(),W.O)
    laws=base_laws()
    for k in range(2,n-1):
        previous=progress(k,previous,laws)
        if checkpoint and k%checkpoint==0:
            print('response',k,'inferences',W.total_lines,'symbols',len(W.expr),flush=True)
            fixed=(a.BELOW,a.INJECT,a.UNIQUE,D.pred,D.last,D.gt,D.zgt,D.DISC,D.div)
            z,u,v,(p,q),bound=previous
            keep=[*laws,*fixed,t.fact(u,p),t.fact(v,q)]
            g,h,i,a.BELOW,a.INJECT,a.UNIQUE,D.pred,D.last,D.gt,D.zgt,D.DISC,D.div,p,q=W.checkpoint(keep,[t.pre])
            previous=z,u,v,(p.n,q.n),bound
            laws=g,h,i
            W.sub.cache_clear()
            W.subst_lemma.cache_clear()
    return previous,laws

def domain(z,b):
    # The unbounded auxiliary rank comparison may appear in cuts.
    # Inside the graph use its bounded equivalent, proved here.
    kw=names(7090,5)
    q=kw[0]
    h=a.condition(z,b)
    decl=a.declared(z,q)
    eq=EQ(z,code(*kw))
    limits=[(k,z) for k in kw]
    g=every(limits,IF(eq,LE(q,b)))
    def wrap(f,xs):
        if not xs:
            assert f==eq
            return hyp(f)
        return choose(f,xs[0],wrap(W.expr[f][2],xs[1:]))
    fwd=intro_all(limits,intro(eq,use(at(hyp(h),q),wrap(decl,kw[1:]))))
    def take(f,xs):
        if not xs:
            assert f.f==eq
            bounds=tc.bounds(a.BELOW,kw)
            lo=[H(flip(f),d) for d in bounds]
            return use(many(hyp(g),*zip(kw,lo)),f)
        return unpack(f,xs[0],lambda u:take(u,xs[1:]))
    rev=gen(q,intro(decl,take(hyp(decl),kw[1:])))
    assert fwd.f==g and fwd.ctx=={h} and rev.f==h and rev.ctx=={g}
    return g,fwd.n,rev.n


def chainstep(k,l,f,d):
    return W.line('c',W.line('cut',k,l,f),-d)


def seal(nxt):
    z,u,v,(p,q),bound=nxt
    d=a.condition(z,bound)
    g,fwd,rev=domain(z,bound)
    box=AND(g,v)
    idem=chainstep(q,p,u,d)
    # -d,-v,box and -d,-box,v
    into=W.line('and',W.line('w',fwd,-v),idem,g,v)
    out=W.line('or',W.line('w',idem,-g),-g,-v)
    # Get a literal unconditional identity for the guarded tail.
    inner=W.line('cut',rev,idem,d)
    in2=W.line('and',W.line('w',identity(g),-v),inner,g,v)
    W.identities[abs(box)]=W.line('or',in2,-g,-v)
    return box,(out,into)


def actual(z,key,xs):
    # A packed declaration of the specified first coordinate.
    def seal(f,items):
        if not items:
            assert f==key.f
            return key
        _,u,g=W.expr[f]
        return choose(f,items[0],seal(W.sub(g,u,items[0]),items[1:]))
    return seal(a.declared(z,xs[0]),xs[1:])


def notag(z):
    zero=a.declared(z,W.Z)
    entry,stop,live=split(hyp(a.valid(z)),3)
    q,c=names(7390,2)
    s,r,v,i=vs=names(7400,4)
    def visit(p,rest):
        if rest:return unpack(p,rest[0],lambda u:visit(u,rest[1:]))
        def off(ng):
            return absurd(*a.none(trans(flip(use(stop,ng)),p)), -zero)
        def on(g):
            def got(_,h):
                hyp0,tape=split(h)
                de=proj(hyp0,1)
                def read(_,p2):
                    enc=proj(p2,1)
                    su=a.undo(a.INJECT,[q,t.S,t.T,c,add(t.S,t.Q)],[W.Z,*vs],
                                    trans(flip(enc),p))[0]
                    dead=combine(de,lift(su,lambda k:mul(t.h,k)),pa(9,t.h))
                    return absurd(H(dead,g),pa(5,W.O),-zero)
                return get(tape,c,read)
            return get(use(live,g),q,got)
        return decide(t.gate,on,off)
    return prove_by_contra(zero,hyp(zero),visit(hyp(zero),vs))


def ordinary_body(z,c):
    zero=a.declared(z,W.Z)
    regular=hyp(-zero)
    n=norm(z,c)
    body=a.body(z,c)
    ps=[(x,hyp(LT(x,b))) for x,b in inbound(z)]
    bad=hyp(a.bad(z))
    s,cl,m,j,x,y=names(7420,6)
    def kill(*args):
        p=actual(z,proj(args[-1],0),[t.Q,s,t.T,cl,m])
        q=hyp(EQ(W.Z,t.Q))
        return absurd(rw(flip(q),lambda k:a.declared(z,k),p),regular,LT(W.Z,t.Q))
    yes=caseZero(t.Q,lambda e:wrap_ex(bad,[s,cl,m,j,x,y],kill),lambda l:l)
    fwd=use(proj(many(hyp(n),*ps),0),pair(yes,bad))
    fwd=intro_all(inbound(z),intro(bad.f,fwd))
    one=hyp(ordinary(z))
    main=use(many(hyp(body),*ps),proj(one,1))
    def never(i):
        key=hyp(field(z,i))
        return intro(key.f,absurd(actual(z,key,tag(i)),regular,-t.small if i else t.small))
    rev=intro_all(inbound(z),pack(intro(one.f,main),never(0),never(1)))
    clean=notag(z)
    assert fwd.f==body and rev.f==n
    return cut(clean,fwd),cut(clean,rev)


def fromzero(z,b):
    kw=names(7090,5)
    hyp0=hyp(a.condition(z,W.Z))
    f=hyp(a.declared(z,kw[0]))
    p=le_le(use(at(hyp0,kw[0]),f),pa(5,b))
    return gen(kw[0],intro(f.f,p))


def paths(m,x,first,gx,via):
    # On a position of rank at most one, every truncation agrees with the
    # bottom. Keep this chain separate from the growing-rank calculation.
    _,_,v,_,b=first
    _,hold,into=a.laws()
    starts={}
    laws={}
    def basic(z):
        if z not in starts:starts[z]=endgames(z)
        return starts[z]
    prior=basic(V(7046))
    for k in range(2,m+1):
        xt,u,v0,rs=prior
        z=x if k==m else V(7046+((k+1)%2))
        if (z,xt) not in laws:laws[z,xt]=shift_law(z,xt,into,hold,True)
        step=lift_move(z,xt,binder(k),binder(1),u,v0,rs,W.O,laws[z,xt],True)
        _,new,short,(p,q),_=step
        _,med,base,(r,s)=basic(z)
        assert med==short
        d=a.condition(z,W.O)
        prior=z,new,base,(chainstep(p,r,med,d),chainstep(s,q,med,d))
    z,out,base,(p,q)=prior
    assert z==x and out==v
    dz=a.condition(x,W.Z)
    d=a.condition(x,b)
    d1=a.condition(x,W.O)
    def compose(k,i,g,f):
        t1=W.line('cut',fromzero(x,b).n,k,d)
        t2=W.line('cut',fromzero(x,W.O).n,i,d1)
        n=chainstep(t1,t2,v,dz) if g==gx else chainstep(t2,t1,v,dz)
        return Fact(f,frozenset({g,dz}),n)
    return compose(via[0],p,gx,base),compose(via[1],q,base,gx)
def end(n,previous,laws):


    global last_identity
    z,x=V(7040),V(7045)
    first=progress(n-1,previous,laws,x)
    last=progress(n-1,previous,laws,z)
    _,_,v,_,b=first
    _,u0,v0,(p,q),_=last
    gx,via=seal(first)
    gz,(ro,ri)=seal(last)
    last_identity=(abs(gx),W.identities[abs(gx)])
    assert gz==W.sub(gx,x,z)
    grow,hold,into=a.laws()
    steady=shift_law(z,x,into,hold,True)
    _,fresh,prior,(s,r),_=lift_move(z,x,x,binder(n-1),gx,v,via,b,steady,True)
    assert prior==u0 and fresh==play(z,x,gx)
    d=a.condition(z,b)
    ab=chainstep(chainstep(s,p,u0,d),ri,v0,d)
    ba=chainstep(chainstep(ro,q,v0,d),r,u0,d)
    path=paths(n-2,x,first,gx,via)
    to,back=unroll(z,x,gx,path)
    fwd,rev=ordinary_body(z,answer(x,gx))
    to,back=cut(to,fwd),cut(rev,back)
    assert back.f==fresh
    l=Fact(gz,frozenset({fresh,d}),ab)
    h=Fact(fresh,frozenset({gz,d}),ba)
    yes=cut(back,l)
    no=cut(h,to)
    size=mul(t.h,b)
    le=LE(t.Q,size)
    ok=a.valid(z)
    short=apply(at(grow,b),hyp(ok),hyp(le))
    child=answer(x,gx)
    candidate=a.up(child)
    def across(old,new,step):
        def read(low,contents):
            valid,passed=split(contents)
            ready=cut(valid,cut(passed,cut(short,step)))
            return give(new,z,low,pair(valid,ready))
        p=get(hyp(old),z,read)
        assert p.ctx=={le,old}
        return p.n
    first=across(candidate,child,yes)
    second=across(child,candidate,no)
    xs=names(7200,4)
    one=at(gens(xs,a.forward(xs,child)),*axes())
    two=at(gens(xs,a.backward(xs,child)),*axes())
    top=t.up(child)
    toward=use(one,hyp(top))
    away=use(two,hyp(candidate))
    assert toward.f==candidate and away.f==top
    links=(W.line('cut',toward.n,first,candidate),W.line('cut',second,away.n,candidate))
    return top,child,size,links


def build(n,checkpoint=0):
    if n<8:return a.build(n,checkpoint)
    a.prepare()
    previous,laws=warmup(n,checkpoint)
    return end(n,previous,laws)


if __name__=='__main__':
    import sys
    from leanless.orbit import packed
    packed.install()
    depth=int(sys.argv[2])
    t.init(sys.argv[1],R)
    for key in ["h","B","U","b","K","N","params","Q","S","T","V0","q","a","w","aliases","Z","O"]:
        setattr(fs,key,getattr(t,key))
    fs.build=build
    fs.weight=R
    p=fs.close(*fs.sum_proof(depth),depth)
    print('finished',W.total_lines,len(W.expr),flush=True)
    W.out.name=sys.argv[1]
    W.finish(p)

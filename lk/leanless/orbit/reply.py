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


def inbound(z):
    return [(t.Q,z),(t.S,z),(t.T,z),(t.V0,t.B)]


@cache
def limit(z):
    return specialize(a.cap(),z,z,z,t.V0)


@cache
def edge(z,x):
    return some(inbound(z),conj(a.bad(z),LT(x,a.cap()),a.valid(x)))


def play(z,x,f):
    return Ball(x,limit(z),IF(edge(z,x),-f))


def answer(x,f):
    return Bex(x,a.cap(),AND(a.valid(x),f))


def room(z,ls):
    lq,ls,lt=map(weak_lt,ls[:3])
    return D.add_r(D.add_r(a.monotone([lq,ls,lt,pa(15,mul(t.B,t.U)),
            plus_bounds(ls,lq)]),W.O),W.O)


def unroll(z,x,f):
    # The same move unpacked as four short choices and a valid child.
    c=answer(x,f)
    real=play(z,x,f)
    want=a.body(z,c)
    ps=list(map(lambda p:hyp(LT(*p)),inbound(z)))
    bad=hyp(a.bad(z))
    child=hyp(c)
    def attack(lx,data):
        valid,good=split(data)
        move=a.exists(edge(z,x),list(zip(axes(),ps)),pack(bad,lx,valid))
        bound=lt_le(lx,room(z,ps))
        fail=use(inst(hyp(real),x,bound),move)
        return absurd(good,fail,-c)
    p=get(child,x,attack)
    # Discharge the original assumption using contradiction.
    p=prove_by_contra(c,child,p)
    to=intro_all(inbound(z),intro(bad.f,p))
    assert to.f==want and to.ctx=={real}
    def block(lq,ls,lt,lv,props):
        violation,within,ver=split(props,3)
        info=many(hyp(want),*zip(axes(),(lq,ls,lt,lv)))
        ng=use(info,violation)
        new=give(c,x,within,pair(ver,hyp(f)))
        return prove_by_contra(f,new,ng)
    q=wrap_ex(hyp(edge(z,x)),axes(),block)
    back=gen(x,intro(LT(x,limit(z)),intro(edge(z,x),q)))
    assert back.f==real and back.ctx=={want}
    return to,back


def endgames():
    z=V(7046)
    x=V(7040)
    h0=a.body(z,t.small)
    pre=a.body(x,t.small)
    c=answer(x,pre)
    assert c==a.up(t.small)
    D0=a.condition(z,W.O)
    to,back=unroll(z,x,pre)
    first,second=a.start()
    guard=LE(t.Q,W.O)
    yes=Fact(t.small,frozenset({guard,c}),first)
    no=Fact(c,frozenset({guard,t.small}),second)
    miss=hyp(a.bad(z))
    fall=at(a.laws()[-1],W.O)
    # This law was proved for the position variable 7040.
    fall=at(gen(x,fall),z)
    short=apply(fall,miss,hyp(D0))
    def challenge(pr,goal,proof):
        use_case=use(many(pr,*[(v,hyp(LT(v,b))) for v,b in inbound(z)]),miss)
        refute=prove_by_contra(goal,cut(short,proof),use_case)
        return intro_all(inbound(z),intro(miss.f,refute))
    one=challenge(to,t.small,no)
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
        bad,_,ok=split(info,3)
        qsmall=apply(use_inner,bad,hyp(d))
        return apply(pull,ok,qsmall)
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
    to,back=unroll(z,x,gx)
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

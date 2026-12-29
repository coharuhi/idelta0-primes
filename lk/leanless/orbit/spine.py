"""An alternative bound calculation for one-response stabilization.
Keep the rank as a product spine while the formula grows. Reassociate
it just once via a doubling derivation, before introducing the guard.
"""
from leanless.orbit.reply import *
from leanless.orbit import reply as rw0


def powers(h,n):
    x=V(7350)
    def repeat(i,y):
        for _ in range(1<<i):y=mul(h,y)
        return y
    def once(i,u,th,y):
        body=EQ(repeat(i,y),mul(u,y))
        _,k,b=W.expr[-th.f]
        ref=W.line('ex',identity(body),k,b,y)
        return fact(body,W.line('cut',th.n,ref,th.f))
    def follow(first,second):
        s,t0=D.data(first)
        a,b=D.data(second)
        assert a==t0
        if a==b:return first
        u=V(7351)
        n=W.line('eq',u,a,b,EQ(s,u))
        n=W.line('cut',second.n,n,second.f)
        return fact(EQ(s,b),W.line('cut',first.n,n,first.f))
    levels=[]
    u=h
    th=gen(x,refl(mul(u,x)))
    for i in range(n.bit_length()):
        levels.append((u,th))
        if i+1==n.bit_length():break
        lhs=once(i,u,th,repeat(i,x))
        rhs=once(i,u,th,x)
        middle=follow(lhs,lift(rhs,lambda k:mul(u,k)))
        th=gen(x,follow(middle,flip(pa(11,u,u,x))))
        u=mul(u,u)
    acc=refl(W.O)
    for i in reversed(range(n.bit_length())):
        if not n>>i&1:continue
        p,th=levels[i]
        raw,norm=D.data(acc)
        eq=once(i,p,th,raw)
        acc=follow(eq,lift(acc,lambda k:mul(p,k)))
    return acc


def shorten(z,u,v,refs,bound,eq):
    raw,norm=D.data(eq)
    assert raw==bound
    rawd=a.condition(z,raw)
    normd=a.condition(z,norm)
    q=V(7090)
    de=a.declared(z,q)
    take=use(at(hyp(normd),q),hyp(de))
    part=rw(flip(eq),lambda t0:LE(q,t0),take)
    dam=gen(q,intro(de,part))
    assert dam.f==rawd
    def adjust(n):return W.line('cut',dam.n,n,rawd)
    return z,u,v,tuple(map(adjust,refs)),norm


def build(n,checkpoint=0):
    global last_identity
    if n<8:return a.build(n,checkpoint)
    a.prepare()
    normalize=t.normalized
    run=rw0.progress
    t.normalized=lambda b:(mul(t.h,b),[])
    try:
        previous,laws=warmup(n,checkpoint)
        eq=powers(t.h,n-2)
        def final(k,prior,laws,z=None):
            ans=run(k,prior,laws,z)
            return shorten(*ans,eq)
        rw0.progress=final
        ans=end(n,previous,laws)
        last_identity=rw0.last_identity
        return ans
    finally:
        t.normalized=normalize
        rw0.progress=run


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

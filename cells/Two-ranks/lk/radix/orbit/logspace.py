"""Remove radix and storage hypotheses from the exact counter.
The final variables X,H,N are ordinary numbers. H is the project's
bounded floor logarithm of X. Use H >= 2^512, or H >= 2^256 in the shorter proof.
"""
from leanless.smooth.supply import *
from leanless.orbit import packed


def named_log(log,total,laws):
    # A bounded witness prevents copies of a large input term at every
    # position of the arithmetic log graph when specializing scale_logs.
    t=V(1980)
    def graph(x,k):return Bex(t,suc(x),AND(EQ(t,x),log(t,k)))
    def wrap(x,k,pr):
        return give(graph(x,k),x,at(D.gt,x),pair(refl(x),pr))
    def read(x,k,pr):
        def unpacked(_,data):
            eq,lv=split(data)
            return rw(eq,lambda v:log(v,k),lv)
        return get(pr,t,unpacked)
    x,k,j=vs(1310,3)
    px=hyp(LT(W.Z,x))
    def witness(lk,data):
        lx,uniq=split(data)
        other=hyp(graph(x,j))
        same=gen(j,intro(other.f,law(uniq,j,read(x,j,other))))
        obj=pair(wrap(x,k,lx),same)
        return give(Bex(k,x,obj.f),k,lk,obj)
    first=close([x],[px],get(law(total,x,px),k,witness))
    x,k=vs(1440,2)
    zero,step=split(laws)
    here=hyp(graph(x,k))
    even,odd=split(law(step,x,k,read(x,k,here)))
    nxt=pair(wrap(twice(x),suc(k),even),wrap(suc(twice(x)),suc(k),odd))
    second=pair(wrap(W.O,W.Z,zero),close([x,k],[here],nxt))
    return graph,first,second,wrap


def large_inputs(short):
    total=specialize.copy('log_total_full',EQ,permutation())
    laws=specialize.copy('log_rules_full',EQ,permutation())
    log=logarithm()
    if short:
        graph,total,laws,wrap=named_log(log,total,laws)
    else:
        graph,wrap=log,lambda x,k,p:p

    folder=ROOT/'certs' if short else None
    scale=apply(specialize.copy('narrow/scale_logs',graph,directory=folder),total,laws)
    return log,scale,wrap


def length_bound(x,short):
    if not short:return squares(x,8)
    y=squares(x,5)
    return mul(y,mul(y,y))


def length_mono(p,short):
    if not short:return raise_squares(p,8)
    q=raise_squares(p,5)
    return mul_le(q,mul_le(q,q))


def capacity(short=False):
    assert short
    log,scale,wrap=large_inputs(short)
    X,k=vs(1800,2)
    px,lx,high=initial=given([LT(W.Z,X),log(X,k),LE(squares(doublings(W.O,32),3),k)])
    answer=law(scale,X,k,px,wrap(X,k,lx),high)
    return close([X,k],initial,answer)


if __name__=='__main__':
    packed.install()
    start('capacity')
    W.out.name=path('capacity')
    import sys
    finish(capacity('--short' in sys.argv))

"""One output on a row of the quadratic design has a four-bit table
when another row is free. Pack the four bits below 16 and verify every
decomposition. The proof does not count the possible assignments.
"""
from design import *
from triple import split_digit


def iff(f,g):return AND(IF(f,g),IF(g,f))


def binary(ds):
    c=ds[-1]
    for v in reversed(ds[:-1]):c=add(mul(twice(W.O),c),v)
    return c


def table(n,w,r,s,entry,out,meet,local,value,contacts=None,covering=None):
    """Supply contacts to use predetermined positions, or covering to find them."""
    assert (contacts is None)!=(covering is None)
    x,y,t,c=V(157),V(158),V(159),V(162)
    a,b=vs(163,2)
    u,v,z=vs(165,4),vs(169,4),vs(173,4)
    j=V(177)
    base=twice(W.O)
    cap=mul(base,mul(base,mul(base,base)))
    zero,one=W.Z,W.O
    def shape(i,x,a,b):
        l=entry(x,a)
        h=entry(x,b)
        return AND(l if i&1 else -l,h if i&2 else -h)
    def plays(i,k,a,b):
        return Ball(x,n,IF(shape(i,x,a,b),iff(EQ(k,one),out(x))))
    def digits(ds):return [(k,base) for k in ds]
    def answer(a,b,c):
        real=some(digits(u),EQ(c,binary(u)))
        exact=conj(*[plays(i,k,a,b) for i,k in enumerate(v)])
        return AND(real,every(digits(v),IF(EQ(c,binary(v)),exact)))
    if covering is None:
        goal=Bex(c,cap,answer(r,s,c))
    else:
        goal=some([(a,w),(b,w),(c,cap)],answer(a,b,c))
        two=covering()
    pos=lt_trans(pa(6),next_gt(one))
    def use_pair(lr,ls,contacts):
        lx,lt=given([LT(x,n),LT(t,w)])
        def digit(i):
            # Each entry records whether this class has a positive output.
            group=Bex(y,n,AND(shape(i,y,r,s),out(y)))
            sx=hyp(shape(i,x,r,s))
            def representative(ly,q):
                sy,yes=split(q)
                same=inst(contacts,t,lt)
                def point(slot,bit):
                    e=hyp(EQ(t,slot))
                    f,g=split(sx)[bit],split(sy)[bit]
                    if i&(1<<bit):
                        eq=pair(intro(f.f,g),intro(g.f,f))
                    else:
                        eq=pair(intro(-f.f,absurd(hyp(-f.f),f,-g.f)),
                                intro(-g.f,absurd(hyp(-g.f),g,-f.f)))
                    return rw(flip(e),lambda k:iff(entry(x,k),entry(y,k)),eq)
                hit=hyp(meet(t))
                agree=intro(hit.f,cases(use(same,hit),point(r,0),point(s,1)))
                equality=use(many(local,(x,lx),(y,ly),(t,lt)),agree)
                return apply(many(value,(x,lx),(y,ly)),intro_all([(t,w)],equality),yes)
            target=Bex(j,base,plays(i,j,r,s))
            def choose(digit,limit,fwd,bwd):
                body=intro_all([(x,n)],intro(sx.f,pair(fwd,bwd)))
                return give(target,digit,limit,body)
            def yes(flag):
                same=EQ(one,one)
                return choose(one,next_gt(one),intro(same,get(flag,y,representative)),intro(out(x),refl(one)))
            def no(miss):
                eq=hyp(EQ(zero,one))
                never=absurd(L(eq,pa(6)),pa(15,one),out(x))
                hit=give(group,x,lx,pair(sx,hyp(out(x))))
                return choose(zero,pos,intro(eq.f,never),intro(out(x),absurd(hit,miss,eq.f)))
            return decide(group,yes,no)

        def finish_table(bounds,info):
            code=binary(z)
            small=bounds[-1]
            for i in [2,1,0]:
                q=binary(z[i+1:])
                h=binary(z[i:])
                _,hi=D.under(base,h,pos,q,z[i],bounds[i],refl(h))
                small=lt_le(hi,P.scale(base,lt0(small)))
            assert D.data(small)==(code,cap)
            real=put(some(digits(u),EQ(code,binary(u))),list(zip(z,bounds)),refl(code))
            eq=hyp(EQ(code,binary(v)))
            rest=eq
            answers=[]
            for i in range(4):
                if i<3:
                    rest,e=split_digit(pos,binary(z[i+1:]),binary(v[i+1:]),z[i],v[i],
                                       bounds[i],hyp(LT(v[i],base)),rest)
                else:e=rest
                answers.append(rw(e,lambda k:plays(i,k,r,s),info[i]))
            solved=intro_all(digits(v),intro(eq.f,pack(*answers)))
            prefix=[] if covering is None else [(r,lr),(s,ls)]
            return put(goal,prefix+[(code,small)],pair(real,solved))
        def collect(bounds,info):
            i=len(info)
            if i==4:return finish_table(bounds,info)
            return get(digit(i),z[i],lambda l,p:collect(bounds+[l],info+[p]))
        return collect([],[])
    if covering is None:return use_pair(None,None,contacts)
    return wrap_ex(two,[r,s],use_pair)


def prove(path):
    setup(path)
    W.subst_lemma=cache(W.subst_lemma)
    P.init()
    norm,adj,derive=setup_normal()
    d,w=vs(145,2)
    A,B=vs(147,3),vs(150,3)
    n,x,y,t,r,s,c=vs(156,7)
    # Retain the declaration order of the original standalone certificate.
    vs(163,15)
    base=twice(W.O)
    mul(base,mul(base,mul(base,base)))
    pw,ne=given([LT(W.Z,w),-EQ(index(A,d),index(B,d))])
    def meet(t):return EQ(evaluate(A,t),evaluate(B,t))
    def entry(x,t):return R(x,t)
    def other(x,t):return R(add(n,x),t)
    def out(x):return R(twice(n),x)
    eq1=iff(entry(x,t),entry(y,t))
    eq2=iff(other(x,t),other(y,t))
    xy=[(x,n),(y,n)]
    local=hyp(every(xy+[(t,w)],IF(IF(meet(t),eq1),eq2)))
    value=hyp(every(xy,IF(Ball(t,w,eq2),IF(out(y),out(x)))))
    def covering():return cover(A,B,d,w,pw,ne,three_points(norm,derive))
    result=table(n,w,r,s,entry,out,meet,local,value,covering=covering)
    finish(close([d,w,*A,*B,n],[pw,ne,local,value],result))


if __name__=='__main__':prove(sys.argv[1])

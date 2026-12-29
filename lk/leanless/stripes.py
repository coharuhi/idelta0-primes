"""A four-row comparison for two unrelated partitions. All counts are the
same fully expanded primitive short graph. The matching of the partitions
requires only pointwise identities, with no counting hypothesis in it.
"""
import sys
from common import *
import polynomial as P
from leanless import interval as I
from leanless.tiny import vs,every,many
from leanless.clock import law
from proof.library.large_normal import setup_normal

def cutrow(x,i):return add(x,twice(i))
def stripe(x,i):return suc(cutrow(x,i))
def pair_sum(v):return add(v[0],v[1])
def rotate(v):return [*v[2:],*v[:2]]


def divis(x,y,d):
    t,i=V(1890),V(2010)
    z=cutrow(x,Z)
    empty=Ball(t,M,-I.bit(z,t))
    local=I.aligned([cutrow(x,i),stripe(x,i),cutrow(x,suc(i)),z])
    end=I.aligned([cutrow(x,d),z,y,z])
    return conj(empty,Ball(i,d,local),end)


def rowfacts(rows,v):return [I.read(x,y) for x,y in zip(rows,v)]


def total(rows,v,fn,l=None,f=None):
    if l is None:l,f=[],[]
    j=len(l)
    if j==len(rows):return fn(l,f)
    ex=at(proj(at(I.counts,rows[j]),0),I.M)
    return get(ex,v[j],lambda z,p:total(rows,v,fn,l+[z],f+[p]))


def score(terms,weights):
    if weights:return add(mul(weights[0],terms[0]),mul(weights[1],terms[1]))
    return pair_sum(terms)


def compare(rows,v,A,C,weights=()):
    return every([(x,B) for x in v],chain(*rowfacts(rows,v),
                    LE(add(A,score(v,weights)),add(C,score(v[2:],weights[2:])))))

def local(rows,d,A,C,weights=()):
    i=V(2010)
    return Ball(i,d,compare([stripe(x,i) for x in rows],vs(2011,4),A,C,weights))


def transfer(weighted=False):
    # For each of four row families, prove that all the disjoint pieces
    # really do have the claimed aggregate. The four cuts may differ.
    weights=vs(2130,4) if weighted else []
    def increase(j,proof):
        return P.scale(weights[j],proof) if weighted else proof
    x,y=vs(2020,4),vs(2024,4)
    d,a,c=vs(2028,3)
    i=V(2031)
    v=vs(2011,4)
    entry=V(2032)
    before=vs(2036,4)
    piece=vs(2040,4)
    h=[hyp(divis(u,w,d)) for u,w in zip(x,y)]
    rules=[split(p,3) for p in h]
    localbound=hyp(local(x,d,a,c,weights))
    cut=lambda j:[cutrow(u,j) for u in x]
    rows0=cut(Z)
    initial=[]
    for z,rule in zip(rows0,rules):
        zero=use(at(blank,z),rule[0])
        def unit(l,p):return rw(law(zero,entry,l,p),lambda w:I.read(z,w),p)
        initial.append(get(at(proj(at(I.counts,z),0),M),entry,unit))
    lv=list(map(lambda u:hyp(LT(u,B)),v))
    def finish(g,q):
        return intro_all([(u,B) for u in v],intros([p.f for p in g],q))
    def values(rows):return list(map(hyp,rowfacts(rows,v)))
    def target(j):
        return IF(LE(j,d),compare(cut(j),v,mul(j,a),mul(j,c),weights))
    def cost(j):
        return add(mul(j,a),score(v,weights)),add(mul(j,c),score(v[2:],weights[2:]))
    g0=values(rows0)
    empty=[]
    for j in range(4):
        eq=law(blank,rows0[j],rules[j][0],v[j],lv[j],g0[j])
        empty.append(increase(j,same_le(eq if j<2 else flip(eq))))
    base=intro(LE(Z,d),finish(g0,derive(*cost(Z),*empty)))
    upper=hyp(LE(suc(i),d))
    li=lt_le(at(D.gt,i),upper)
    prior=use(hyp(target(i)),weak_lt(li))
    sets=cut(i)
    next0=cut(suc(i))
    bands=[stripe(u,i) for u in x]
    top=values(next0)
    def advance(lp,gp,ls,gs):
        left=apply(many(prior,*zip(before,lp)),*gp)
        right=apply(many(inst(localbound,i,li),*zip(piece,ls)),*gs)
        gain=[]
        for j in range(4):
            step=inst(rules[j][1],i,li)
            align=use(at(matches,sets[j],bands[j],next0[j],rows0[j]),step)
            same=law(align,before[j],lp[j],piece[j],ls[j],v[j],lv[j],Z,I.zero,
                     gp[j],gs[j],top[j],initial[j])
            gain.append(increase(j,same_le(flip(same) if j<2 else same)))
        return derive(*cost(suc(i)),left,right,*gain)
    new=total(sets,before,lambda l,f:total(bands,piece,lambda l0,f0:advance(l,f,l0,f0)))
    step=intro(upper.f,finish(top,new))
    all0=induction(i,target(i),base,step)
    last=use(at(all0,d),pa(15,d))
    tops=values(y)
    def apply_final(lp,gp):
        left=apply(many(last,*zip(before,lp)),*gp)
        gain=[]
        for j in range(4):
            row0=rows0[j]
            same=law(matches,cut(d)[j],row0,y[j],row0,rules[j][2],before[j],lp[j],Z,I.zero,v[j],lv[j],
                     Z,I.zero,gp[j],initial[j],tops[j],initial[j])
            gain.append(increase(j,same_le(flip(same) if j<2 else same)))
        return derive(*cost(d),left,*gain)
    out=finish(tops,total(cut(d),before,apply_final))
    return gens([*x,*y,d,a,c,*weights],intros([g.f for g in h]+[localbound.f],out))


def cross(pr):
    # Lower estimate on one family of stripes and upper estimate on another.
    x,y,r=vs(2045,4),vs(2049,4),vs(2053,4)
    m,n,a,b,d=vs(2057,5)
    vx=vs(2062,4)
    left=[hyp(divis(u,w,m)) for u,w in zip(x,r)]
    right=[hyp(divis(u,w,n)) for u,w in zip(y,r)]
    lower=hyp(local(rotate(x),m,a,b))
    upper=hyp(local(y,n,Z,d))
    first=law(pr,*rotate(x),*rotate(r),m,a,b,*rotate(left),lower)
    second=law(pr,*y,*r,n,Z,d,*right,upper)
    def go(l,f):
        L=apply(many(first,*zip(rotate(vx),rotate(l))),*rotate(f))
        U=apply(many(second,*zip(vx,l)),*f)
        return derive(mul(m,a),add(mul(m,b),mul(n,d)),L,U)
    out=total(r,vx,go)
    result=gens([*x,*y,*r,m,n,a,b,d],intros([p.f for p in left+right+[lower,upper]],out))
    return result



def extract(crossing):
    # The first two signed rows may be the same row. This gives
    # 2*parent - child_0 - child_1 and also its opposite.
    x,y,r=vs(2045,4),vs(2049,4),vs(2053,4)
    m,n=vs(2057,2)
    a=vs(2070,4)
    e,d=vs(2074,2)
    i=V(2010)
    v=vs(2011,4)
    A=add(*a[:2])
    C=add(add(*a[2:]),twice(twice(e)))
    frame=list(map(hyp,[divis(u,w,m) for u,w in zip(x,r)]+[divis(u,w,n) for u,w in zip(y,r)]))
    rows=[stripe(u,i) for u in x]
    s=V(2076)
    def margin(j,z):
        return LE(a[j],add(z,e)) if j<2 else LE(z,add(a[j],e))
    source=hyp(Ball(i,m,conj(*(Ball(s,B,IF(I.read(row,s),margin(j,s))) for j,row in enumerate(rows)))))
    li=hyp(LT(i,m))
    lp=[hyp(LT(u,B)) for u in v]
    flags=list(map(hyp,rowfacts(rotate(rows),v)))
    parts=split(inst(source,i,li),4)
    terms=[law(t,u,l,g) for t,u,l,g in zip(parts,rotate(v),rotate(lp),rotate(flags))]
    tot=derive(add(A,pair_sum(v)),add(C,pair_sum(v[2:])),*terms)
    ok=intro_all([(i,m),*((u,B) for u in v)],intros([p.f for p in flags],tot))
    upper=hyp(local(y,n,Z,d))
    bad=hyp(LT(add(mul(m,C),mul(n,d)),mul(m,A)))
    small=law(crossing,*x,*y,*r,m,n,A,C,d,*frame,ok,upper)
    found=prove_by_contra(upper.f,bad,small)
    return gens([*x,*y,*r,m,n,*a,e,d],intros([h.f for h in frame]+[source.f,bad.f],found))


def build(depth):
    global matches,blank,Z,O,B,M,derive
    I.start(depth,'certs/narrow/stripes.lk')
    Z,O,B,M=W.Z,W.O,I.B,I.M
    I.norm,I.adj,derive=setup_normal()
    matches=I.sums_equal()
    blank=I.fixed(False)
    tc=transfer()
    print('transfer',W.total_lines,flush=True)
    both=cross(tc)
    witness=extract(both)
    all0=pack(I.counts,matches,blank,tc,both,witness)
    th=gens([I.h,B,I.U,I.b,M],intros(I.base,all0))
    from leanless.padded import enlarge
    from leanless.scale import squares
    xs=vs(1970,4)
    conditions,frame,inputs=enlarge(*xs,depth)
    size=LE(M,squares(frame[0],depth))
    proof=law(th,*frame,M,*inputs,hyp(size))
    W.finish(gens([*xs,M],intros([*conditions,size],proof)))
    print('stripes',W.total_lines,len(W.expr),flush=True)

if __name__=='__main__':
    sys.setrecursionlimit(50000)
    build(int(sys.argv[1]) if len(sys.argv)>1 else 2)

"""One-list simultaneous flattening from local splitting and decodability.
Both the small-domain pigeonhole proof and the bit counter are literal LK.
"""
import sys
from common import *
from leanless.tiny import vs,every,some,many
from leanless import interval as I
from leanless.stripes import total
from leanless.clock import law
from proof.library.large_normal import setup_normal
import polynomial as P
import inst as specialize
import amplify as amp


def flatten(detector=None):
    # N rows, J bits to choose, S states, A advice strings, error E per bit.
    J,N,S,A,E,i,p,c,q,x,y,u,v,r,s,x0,x1,y0,y1,z=vs(2200,20)
    X,k,b=vs(2220,3)
    def cell(i,p):return add(mul(i,S),p)
    def ok(i,p):return R(suc(twice(cell(i,p))),Z)
    def link(i,x,y):return R(twice(add(mul(add(mul(i,N),x),N),y)),Z)
    def ordinary(i,p,x):return suc(twice(twice(add(mul(cell(i,p),N),x))))
    def mate(i,p,x):return add(ordinary(i,p,x),twice(O))
    def accept(c,z):return R(twice(add(mul(cell(i,p),twice(A)),c)),suc(z))
    iso=detector(accept,A,c) if detector else None
    address=iso.address if iso else accept
    t,l,small=split(specialize.copy('narrow/wphp_size',address),3)
    params=[A,X,b,k]
    ready=at(small,*params)
    hs=[]
    for _ in range(5):
        h=hyp(-W.expr[ready.f][1])
        hs.append(h.f)
        ready=use(ready,h)
    choice=law(ready,A,hyp(hs[0]),pa(15,A))
    coll=amp.collision(twice(A),A,address)
    full=amp.total(twice(A),A,address)
    assert choice.f==IF(full,coll)
    missing=prove_by_contra(full,use(choice,hyp(full)),iso.disjoint(coll) if iso else hyp(-coll))
    if iso:
        params+=iso.params
        hs+=iso.given
    print('advice',W.total_lines,flush=True)
    no_label=-Bex(V(144),A,address(c,V(144)))
    step_id=suc(i)
    ix=[(x,N),(y,N)]
    read2=[(u,B),(v,B)]
    def test(a,b,flag):
        return every(read2,chain(I.read(a,u),I.read(b,v),flag))
    def discrepancy(x):
        a,b=ordinary(step_id,q,x),mate(step_id,q,x)
        estimate=AND(LE(r,add(s,E)),LE(s,add(r,E)))
        consequence=IF(-estimate,iso.box) if iso else IF(no_label,estimate)
        return every([(r,B),(s,B)],chain(I.read(a,r),I.read(b,s),consequence))
    def line_ids(x,a,b):
        return [ordinary(step_id,q,x),mate(step_id,q,x),ordinary(i,p,a),ordinary(i,p,b)]
    old_points=[(t,N) for t in (x0,x1,y0,y1)]
    links=some(old_points,conj(link(i,x0,y0),link(i,x1,y1),
             I.aligned(line_ids(x,x0,x1)),I.aligned(line_ids(y,y0,y1))))
    fitted=every(ix,IF(link(step_id,x,y),links))
    transition=Bex(q,S,conj(ok(step_id,q),Ball(x,N,discrepancy(x)),fitted))
    all_choices=Ball(c,twice(A),transition)
    protocol=every([(i,J),(p,S)],IF(ok(i,p),all_choices if iso else AND(-coll,all_choices)))
    start=Bex(p,S,ok(Z,p))
    trivial=every(ix,IF(link(Z,x,y),EQ(x,y)))
    def target(i,u,v):return LE(u,add(v,mul(i,E)))
    def good(i,p):
        mark=test(ordinary(i,p,x),ordinary(i,p,y),target(i,u,v))
        return every(ix,IF(link(i,x,y),mark))
    def final(i):return Bex(p,S,AND(ok(i,p),good(i,p)))
    def claim(i):return IF(LE(i,J),final(i))
    lx,ly,lu,lv=[hyp(LT(x,m)) for x,m in ix+read2]
    def finish(i,p,lo,ad,hrel,ux,vy,score):
        bound=intro_all(read2,intros([ux.f,vy.f],score))
        exact=intro_all(ix,intro(hrel.f,bound))
        return give(final(i),p,lo,pair(ad,exact))
    def first(lp,valid):
        lnk=hyp(link(Z,x,y))
        eq=law(hyp(trivial),x,lx,y,ly,lnk)
        l0=ordinary(Z,p,x)
        a,b0=hyp(I.read(l0,u)),hyp(I.read(ordinary(Z,p,y),v))
        # Rewrite the row index before using uniqueness of the counter.
        row=lift(flip(eq),lambda t:ordinary(Z,p,t))
        match=rw(row,lambda t:I.read(t,v),b0)
        single=proj(proj(proj(at(I.counts,l0),1),1),0)
        eq0=law(single,M,u,lu,v,lv,a,match)
        score=derive(u,add(v,mul(Z,E)),same_le(eq0))
        return finish(Z,p,lp,valid,lnk,a,b0,score)
    base=intro(LE(Z,J),get(hyp(start),p,first))
    hi=hyp(LE(step_id,J))
    li=lt_le(at(D.gt,i),hi)
    ih=use(hyp(claim(i)),weak_lt(li))
    def from_state(lp,info):
        live,before=split(info)
        permitted=law(hyp(protocol),i,li,p,lp,live)
        if iso:pick,omit=permitted,missing
        else:
            forbid,pick=split(permitted)
            omit=cut(forbid,missing)
        def select(lc,fresh):
            # Alpha variants of the last advice index are avoided by
            # expressing the guard with the actual pigeonhole binder.
            assert fresh.f==no_label
            blocked=iso.exclude(fresh) if iso else None
            def next0(lq,out):
                valid,gap,relabel=split(out,3)
                joint=hyp(link(step_id,x,y))
                Xs=line_ids(x,x0,x1)
                Ys=line_ids(y,y0,y1)
                gx,gy=hyp(I.read(Xs[0],u)),hyp(I.read(Ys[0],v))
                def advance(lx0,lx1,ly0,ly1,data):
                    h0,h1,match1,match2=split(data,4)
                    vars0=vs(2224,6)
                    def calculate(ls,gs):
                        def at_point(t,w,lt,lw,g,ix,ys,align):
                            rows=ys
                            a,j,k=ix
                            eq=law(matches,*rows,align,w,lw,vars0[a],ls[a],vars0[j],ls[j],vars0[k],ls[k],
                                  g,gs[a],gs[j],gs[k])
                            rule=law(gap,t,lt,w,lw,vars0[a],ls[a],g,gs[a])
                            if iso:
                                bad=hyp(-W.expr[rule.f][1])
                                thin=prove_by_contra(bad.f,use(rule,bad),blocked)
                            else:thin=use(rule,fresh)
                            return eq,thin
                        eq1,g1=at_point(x,u,lx,lu,gx,[0,1,2],Xs,match1)
                        eq2,g2=at_point(y,v,ly,lv,gy,[3,4,5],Ys,match2)
                        def prior(x,y,lx,ly,link,j):
                            return law(before,x,lx,y,ly,link,vars0[j],ls[j],vars0[j+3],ls[j+3],gs[j],gs[j+3])
                        q0=prior(x0,y0,lx0,ly0,h0,1)
                        q1=prior(x1,y1,lx1,ly1,h1,2)
                        two=twice(O)
                        result=derive(mul(two,u),mul(two,add(v,mul(step_id,E))),
                                      proj(g1,0),same_le(eq1),q0,q1,same_le(flip(eq2)),proj(g2,1))
                        return cancel_times(twice_pos(pa(6)),result)
                    return total([*Xs[1:],*Ys[1:]],vars0,calculate)
                lower=law(relabel,x,lx,y,ly,joint)
                score=wrap_ex(lower,[x0,x1,y0,y1],advance)
                return finish(step_id,q,lq,valid,joint,gx,gy,score)
            return get(inst(pick,c,lc),q,next0)
        return get(omit,c,select)
    step=intro(hi.f,get(ih,p,from_state))
    all_i=induction(i,claim(i),base,step)
    last=use(at(all_i,J),pa(15,J))
    th=gens([J,N,S,E,*params],intros([*hs,start,trivial,protocol],last))
    return t,l,th


def main(depth):
    global Z,O,M,B,derive,matches
    I.start(depth,'certs/narrow/sampler.lk')
    Z,O,M,B=W.Z,W.O,I.M,I.B
    I.norm,I.adj,derive=setup_normal()
    matches=I.sums_equal()
    t,l,th=flatten()
    combined=gens([I.h,B,I.U,I.b,M],intros(I.base,pack(I.counts,matches,th)))
    from leanless.padded import enlarge
    from leanless.scale import squares
    xs=vs(1970,4)
    conditions,frame,inputs=enlarge(*xs,depth)
    size=LE(M,squares(frame[0],depth))
    proof=law(combined,*frame,M,*inputs,hyp(size))
    W.finish(pack(t,l,gens([*xs,M],intros([*conditions,size],proof))))
    print('sampler',W.total_lines,len(W.expr),flush=True)


if __name__=='__main__':
    sys.setrecursionlimit(50000)
    main(int(sys.argv[1]) if len(sys.argv)>1 else 2)

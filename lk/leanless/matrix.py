"""A counted version of the binary list estimate.

Use binary rows of the single counter. The large tables are accessed by
their row indices only. Every partition is given by pointwise hypotheses.
"""
import sys
from common import *
from leanless import interval as I, stripes as T
from leanless.stripes import stripe,divis,total,rowfacts
from leanless.tiny import vs,every,many,some
from leanless.clock import law
from proof.library.large_normal import setup_normal
import polynomial as P


def add3(x,y,z):return add(x,add(y,z))
def four(t):return twice(twice(t))
def square(t):return mul(t,t)
def by(x,p):return P.scale(x,p)


def sweep(bases,rows,n,alpha,gamma,coef,part,callback,inner=False):
    # Produce a signed total inequality using the general transfer.
    th=law(transfer,*bases,*rows,n,alpha,gamma,*coef,*part)
    i,*v=vs(2010 if inner else 2290,5)
    ls=[hyp(LT(x,B)) for x in v]
    fs=list(map(hyp,rowfacts([stripe(y,i) for y in bases],v)))
    li=hyp(LT(i,n))
    lhs=add(alpha,T.score(v,coef))
    rhs=add(gamma,T.score(v[2:],coef[2:]))
    addition=callback(i,li,v,ls,fs)
    local=derive(lhs,rhs,*addition)
    rule=intros([f.f for f in fs],local)
    for z,a,b in reversed(list(zip(vs(2010,5),[i,*v],[n,B,B,B,B]))):
        hyp0=intro(LT(a,b),rule)
        body=sub(hyp0.f,a,z)
        rule=Fact(-E(z,-body),hyp0.ctx,line('all',hyp0.n,z,body,a))
    return use(th,rule)

def take(pr,v,l,f):return apply(many(pr,*zip(v,l)),*f)
def one(row,t,cond):return Ball(t,B,IF(I.read(row,t),cond))
def two(a,b,u,v,cond):return every([(u,B),(v,B)],chain(I.read(a,u),I.read(b,v),cond))
def twice_each(a,b):return [a,a,b,b]
def embed(x,j):return add(x,mul(j,suc(twice(p))))


def horizontal():
    j,k,u,v=vs(2270,4)
    def clause(j):
        hits=add(H,j)
        subseq=embed(H0,j)
        pair=embed(C0,j)
        cert=two(stripe(pair,k),stripe(subseq,k),u,v,LE(twice(u),add3(N,mul(d,W0),mul(N,v))))
        return conj(one(stripe(grows,j),u,LE(mul(suc(r),mul(p,N)),mul(twice(r),u))),
             one(hits,v,LE(v,d)),divis(pair,stripe(crows,j),p),divis(subseq,hits,p),Ball(k,p,cert))
    ready=hyp(Ball(j,p,clause(j)))
    alpha=twice(mul(suc(r),mul(p,N)))
    gamma=mul(square(r),mul(add(p,twice(d)),N))
    def stage(i,li,a,l,f):
        good,bound,cp,hp,local=split(inst(ready,i,li),5)
        high=law(good,a[2],l[2],f[2])
        hits=add(H,i)
        def pair(k,lk,v,lb,g):
            return [law(local,k,lk,v[0],lb[0],v[2],lb[2],g[0],g[2])]
        inner=sweep(twice_each(embed(C0,i),embed(H0,i)),twice_each(stripe(crows,i),hits),
             p,Z,add(N,mul(d,W0)),[twice(O),Z,N,Z],twice_each(cp,hp),pair,True)
        def row(lh,gh):
            low=law(bound,u,lh[0],gh[0])
            score=take(inner,twice_each(a[0],u),twice_each(l[0],lh[0]),twice_each(f[0],gh[0]))
            return derive(twice(a[0]),mul(add(p,twice(d)),N),score,by(N,low))
        price=total([hits],[u],row)
        return [high,high,by(square(r),price)]
    total0=sweep(twice_each(crows,grows),twice_each(C,G),p,alpha,gamma,
                 [twice(square(r)),Z,four(r),Z],twice_each(horizontalC,horizontalG),stage)
    return ready,total0


def vertical():
    t,j,u,v,w,l,m=vs(2274,7)
    def clause(t):
        ones=add(A,t)
        ag,ac,ae=[embed(x,t) for x in [G1,C1,A1]]
        bounds=every([(u,B),(v,B),(w,B)],
             chain(I.read(stripe(ag,j),u),I.read(stripe(ac,j),v),I.read(stripe(ae,j),w),
             AND(LE(u,mul(p,w)),LE(add(m,mul(l,w)),add(v,mul(m,w))))))
        how=one(ones,l,Bex(m,suc(p),AND(EQ(add(l,m),p),Ball(j,p,bounds))))
        return conj(divis(ag,stripe(gcols,t),p),divis(ac,stripe(ccols,t),p),divis(ae,ones,p),how)
    ready=hyp(Ball(t,N,clause(t)))
    alpha=mul(square(r),square(p))
    gamma=mul(suc(twice(r)),square(p))
    scale=twice(square(r))
    def stage(i,li,a,lv,f):
        gp,cp,bp,read=split(inst(ready,i,li),4)
        ones=add(A,i)
        ag,ac,ae=[embed(x,i) for x in [G1,C1,A1]]
        def all_z(ll,gl):
            def each(lm,data):
                eq,local=split(data)
                def cell(j,lj,v,lb,g):
                    top,low=split(law(local,j,lj,v[0],lb[0],v[2],lb[2],v[1],lb[1],g[0],g[2],g[1]))
                    single=split(at(I.counts,stripe(ae,j)),5)[2]
                    agree=law(single,M,v[1],lb[1],v[3],lb[3],g[1],g[3])
                    return [by(four(r),top),by(scale,low),by(add(mul(four(r),p),mul(scale,m)),same_le(agree))]
                weights=[four(r),mul(scale,l),scale,add(mul(four(r),p),mul(scale,m))]
                groups=sweep([ag,ae,ac,ae],[stripe(gcols,i),ones,stripe(ccols,i),ones],p,mul(scale,m),
                             Z,weights,[gp,bp,cp,bp],cell,True)
                def quad(x,y):return [x[0],y[0],x[2],y[0]]
                result=take(groups,quad(a,[l]),quad(lv,ll),quad(f,gl))
                am=P.nonnegative(mul(r,l),add(mul(r,m),p))
                plus=by(add(mul(twice(r),p),mul(square(r),m)),same_le(eq))
                minus=by(mul(square(r),add(p,l)),same_le(flip(eq)))
                return derive(add(alpha,mul(four(r),a[0])),add(gamma,mul(scale,a[2])),result,am,plus,minus)
            return get(law(read,l,ll[0],gl[0]),m,each)
        return [total([ones],[l],all_z)]
    total0=sweep(twice_each(gcols,ccols),twice_each(G,C),N,alpha,gamma,
                 [four(r),Z,scale,Z],twice_each(verticalG,verticalC),stage)
    return ready,total0


def bound():
    global p,W0,d,r,N,G,C,H,A,grows,crows,gcols,ccols,C0,H0,G1,C1,A1
    global horizontalC,horizontalG,verticalC,verticalG
    p,W0,d,r,G,C,H,A,grows,crows,gcols,ccols,C0,H0,G1,C1,A1=xs=vs(2240,17)
    N=mul(p,W0)
    pos,unit=map(hyp,[LT(Z,p),LT(Z,W0)])
    pn=D.L(pa(9,p),D.mul_l(pos,unit))
    scale=mul(p,N)
    pscale=D.L(pa(9,p),D.mul_l(pos,pn))
    horizontalG,horizontalC,verticalG,verticalC=cuts=[hyp(divis(x,y,n)) for x,y,n in
                [(grows,G,p),(crows,C,p),(gcols,G,N),(ccols,C,N)]]
    first,left=horizontal()
    print('horizontal',W.total_lines,flush=True)
    second,right=vertical()
    print('vertical',W.total_lines,flush=True)
    u,v=vs(2281,2)
    def finish(lb,f):
        ab=take(left,twice_each(v,u),twice_each(lb[1],lb[0]),twice_each(f[1],f[0]))
        ba=take(right,twice_each(u,v),twice_each(lb[0],lb[1]),twice_each(f[0],f[1]))
        price=derive(mul(scale,p),mul(scale,twice(mul(d,square(r)))),ab,ba)
        return cancel_times(pscale,price)
    done=total([G,C],[u,v],finish)
    return gens(xs,intros([h.f for h in [pos,unit,*cuts,first,second]],done))


def main(depth):
    global Z,O,M,B,derive,transfer
    I.start(depth,'certs/narrow/matrix.lk')
    Z,O,M,B=W.Z,W.O,I.M,I.B
    I.norm,I.adj,derive=setup_normal()
    T.M,T.B,T.Z,T.O,T.derive=M,B,Z,O,derive
    T.matches=I.sums_equal()
    T.blank=I.fixed(False)
    transfer=T.transfer(True)
    print('weighted',W.total_lines,flush=True)
    result=bound()
    th=gens([I.h,B,I.U,I.b,M],intros(I.base,pack(I.counts,T.matches,T.blank,transfer,result)))
    from leanless.padded import enlarge
    from leanless.scale import squares
    xs=vs(1970,4)
    conditions,frame,inputs=enlarge(*xs,depth)
    size=LE(M,squares(frame[0],depth))
    proof=law(th,*frame,M,*inputs,hyp(size))
    W.finish(gens([*xs,M],intros([*conditions,size],proof)))
    print('matrix',W.total_lines,len(W.expr),flush=True)

if __name__=='__main__':
    sys.setrecursionlimit(50000)
    main(int(sys.argv[1]) if len(sys.argv)>1 else 2)

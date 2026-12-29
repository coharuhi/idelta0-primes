"""One simultaneous tree comparison. Four ordinary terms and one
prefix-dependent correction. All assertions concern the single predicate R.
"""
from common import *
from leanless.tiny import vs,every,some
from leanless.clock import law
from proof.library.large_normal import setup_normal
import polynomial as P
import sys


def proof():
    N,K,B,D0,e0,e1,e2,e3,F=xs=vs(2320,9)
    h,x=vs(2330,2)
    point=vs(2340,7)
    left0,right0=vs(2350,7),vs(2360,7)
    Z,O=W.Z,W.O
    errors=[e0,e1,e2,e3]
    M=suc(mul(B,B))
    U=suc(B)
    widths=[M]*4+[U]*3
    def plus(*args):
        return args[0] if len(args)==1 else add(args[0],plus(*args[1:]))
    cost=plus(*errors,mul(B,F))
    def mark(h,x,row):
        code=Z
        for d,t in zip(widths,row):code=add(mul(d,code),t)
        return R(add(mul(K,h),x),code)
    def apart(lo,hi,err):
        return AND(LE(lo,add(hi,err)),LE(hi,add(lo,err)))
    def side(row,rev=False):
        a,b,c,d,s,u,v=row
        return plus(c,d,mul(s,v)) if rev else plus(a,b,mul(u,v))
    def terms(row):return list(zip(row,widths))
    def variables(row):return [(x,K),*terms(row)]
    def allowance(h):return add(twice(D0),mul(h,cost))
    def result(h,row):
        return apart(twice(side(row)),twice(side(row,True)),allowance(h))
    a,b,c,d,s,u,v=point
    r,t,w=left0[4:]
    r1,t1,w1=right0[4:]
    direct=conj(EQ(s,u),EQ(r,t),EQ(r1,t1))
    fixed=conj(EQ(t,u),EQ(w,v),EQ(t1,u),EQ(w1,v),apart(twice(s),add(r,r1),F))
    local=[apart(twice(p),add(l,k),e) for p,l,k,e in zip(point,left0,right0,errors)]
    fixed_rows=conj(LT(twice(x),K),LT(suc(twice(x)),K),
                    mark(h,twice(x),left0),mark(h,suc(twice(x)),right0),*local,OR(direct,fixed))
    zero=hyp(every(variables(point),IF(mark(Z,x,point),apart(side(point),side(point,True),D0))))
    step=hyp(every([(h,N),*variables(point)],IF(mark(suc(h),x,point),
               some(terms(left0)+terms(right0),fixed_rows))))
    def claim(h):
        return IF(LE(h,N),every(variables(point),IF(mark(h,x,point),result(h,point))))
    limits=[hyp(LT(q,b)) for q,b in variables(point)]
    def args(row,bounds):
        return [v for item in zip(row,bounds) for v in item]
    norm,adj,derive=setup_normal()
    init=hyp(mark(Z,x,point))
    low=law(zero,*args([x,*point],limits),init)
    signs=split(low)
    def base(rev):
        return derive(twice(side(point,rev)),add(twice(side(point,not rev)),allowance(Z)),
                      P.scale(twice(O),signs[rev]))
    start=intro(LE(Z,N),intro_all(variables(point),intro(init.f,pair(base(False),base(True)))))
    prev=hyp(claim(h))
    room=hyp(LE(suc(h),N))
    lh=lt_le(at(D.gt,h),room)
    ih=use(prev,weak_lt(lh))
    after=hyp(mark(suc(h),x,point))
    children=law(step,h,lh,*args([x,*point],limits),after)
    def supply(*data):
        bounds=data[:-1]
        l,r0,ml,mr,*more=split(data[-1],9)
        channel=more[:4]
        alternative=more[4]
        il=split(law(ih,twice(x),l,*args(left0,bounds[:7]),ml))
        ir=split(law(ih,suc(twice(x)),r0,*args(right0,bounds[7:]),mr))
        vv=D.from_succ(v,B,limits[-1])
        def correction(rev):
            # residual is (u-s)*v. Bound twice this residual by the
            # sum of its children's residuals plus B*F, without subtraction.
            plus0,minus0=mul(u,v),mul(s,v)
            plus1,minus1=add(mul(t,w),mul(t1,w1)),add(mul(r,w),mul(r1,w1))
            lh0=add(twice(plus0),minus1)
            rh0=add(twice(minus0),plus1)
            if rev:lh0,rh0=rh0,lh0
            target=add(rh0,mul(B,F))
            def leq(eq,flag):return same_le(flip(eq) if flag else eq)
            eq,el,er=split(hyp(direct),3)
            nocharge=derive(lh0,target,
                    P.scale(twice(v),leq(eq,not rev)),
                    P.scale(w,leq(el,rev)),P.scale(w1,leq(er,rev)),pa(5,mul(B,F)))
            et,ew,et1,ew1,avg=split(hyp(fixed),5)
            # Replace both child coefficients by the common v, then use
            # the ordinary tree estimate for the fifth entry.
            us=P.both(et,ew,mul)
            us1=P.both(et1,ew1,mul)
            rs=lift(ew,lambda e:mul(r,e))
            rs1=lift(ew1,lambda e:mul(r1,e))
            moved=derive(lh0,target,leq(us,not rev),leq(us1,not rev),leq(rs,rev),leq(rs1,rev),
                         P.scale(v,proj(avg,0 if rev else 1)),P.scale(F,vv))
            return cases(alternative,nocharge,moved)
        def advance(rev):
            step0=[proj(g,int(rev^(j>=2))) for j,g in enumerate(channel)]
            targets=twice(side(point,rev)),add(twice(side(point,not rev)),allowance(suc(h)))
            inc=derive(mul(twice(O),targets[0]),mul(twice(O),targets[1]),
                      il[rev],ir[rev],*[P.scale(twice(O),f) for f in [*step0,correction(rev)]])
            return cancel_times(twice_pos(pa(6)),inc)
        return pair(advance(False),advance(True))
    done=wrap_ex(children,left0+right0,supply)
    st=intro(room.f,intro_all(variables(point),intro(after.f,done)))
    result0=law(induction(h,claim(h),start,st),N,pa(15,N))
    # At the root the frozen term is zero.
    top=hyp(mark(N,x,point))
    cancel=hyp(EQ(s,u))
    output=split(law(result0,*args([x,*point],limits),top))
    def close(rev):
        first,second=(add(c,d),add(a,b)) if rev else (add(a,b),add(c,d))
        return derive(twice(first),add(twice(second),allowance(N)),output[rev],
                      P.scale(twice(v),same_le(flip(cancel) if rev else cancel)))
    conclusion=intro_all(variables(point),intros([top.f,cancel.f],pair(close(False),close(True))))
    return gens(xs,intros([zero.f,step.f],conclusion))


if __name__=='__main__':
    sys.setrecursionlimit(50000)
    setup('certs/narrow/conditioning.lk')
    W.subst_lemma=cache(W.subst_lemma)
    P.init()
    th=proof()
    W.finish(th)
    print('conditioning',W.total_lines)

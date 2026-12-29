"""One arithmetic formula for every interval width, including odd widths.
The dyadic predicate is exactly the one used in the original bounded arithmetic proof.
"""
from leanless.cyclic import *
from leanless.tiny import ors


def dy(x):
    i,j,k=vs(240,3)
    return AND(LT(W.Z,x),every([(i,suc(x)),(j,suc(x))],chain(
        EQ(mul(i,j),x),LT(W.O,i),Bex(k,suc(i),EQ(twice(k),i)))))


def proof(extended=False):
    from divisors import (dvd,multiple,div_one,le_div,pos_div,read_div,dtrans,
            div_prod,div_other,extremum,factor_bounds,under,close,one_l,le1)
    Z,O=W.Z,W.O
    n,a,h,d,t,l,col=vs(2240,7)
    i,j,b,c,m,x,w,y,z,q,k=vs(2250,11)
    norm,adj,derive=setup_normal()
    def common(a,t):return AND(dvd(t,n),dvd(t,a))
    def form(a,h,d):
        v=V(2280)
        return conj(LT(Z,h),dvd(h,n),EQ(a,mul(h,d)),
                    Ball(v,suc(n),IF(common(a,v),LE(v,h))))
    def read(a,l,t):
        u,v=vs(2281,2)
        return some([(u,suc(a)),(v,suc(a))],AND(form(a,u,v),row(l,v,u,t,col)))
    def face(a):
        return some([(h,suc(a)),(d,suc(a))],form(a,h,d))
    dn=hyp(dy(n))
    pn=proj(dn,0)
    pa0=hyp(LT(Z,a))
    fa=hyp(form(a,h,d))
    ph,hn,ad,maxh=split(fa,4)
    def max_exists():
        def found(h0,lh,hit,high):
            dh,da=split(hit)
            p0=pos_div(pa0,da)
            v=V(2280)
            hv=hyp(common(a,v))
            lv=hyp(LT(v,suc(n)))
            mx=intro_all([(v,suc(n))],intro(hv.f,high(v,lv,hv)))
            def giveone(d0,ld,eq):
                return intro_exists(face(a),[(h0,under(le_div(pa0,da))),(d0,ld)],pack(p0,dh,eq,mx))
            return read_div(da,giveone)
        return close([n,a],[dn,pa0],extremum(lambda v:common(a,v),suc(n),O,under(le1(pn)),
                         pair(div_one(n),div_one(a)),found,True))
    exists=max_exists()
    def cancel(pos,eq):
        return D.anti(cancel_times(pos,same_le(eq)),cancel_times(pos,same_le(flip(eq))))
    def same():
        other=hyp(form(a,i,j))
        pi,ni,ai,maxi=split(other,4)
        one=law(maxh,i,under(le_div(pn,ni)),pair(ni,multiple(i,j,a,ai)))
        two=law(maxi,h,under(le_div(pn,hn)),pair(hn,multiple(h,d,a,ad)))
        eq=D.anti(two,one)
        eq2=cancel(ph,combine(flip(ad),ai,lift(flip(eq),lambda u:mul(u,j))))
        return close([n,a,h,d,i,j],[dn,fa,other],pair(eq,eq2))
    unique=same()
    def even(t,tn,big,fn):
        def useq(q0,lq,eq):
            half=law(proj(dn,1),t,under(le_div(pn,tn)),q0,lq,flip(eq),big)
            return get(half,k,fn)
        return read_div(tn,useq)
    def twice_width():
        fits=hyp(LE(twice(a),n))
        hle=factor_bounds(pa0,ad)[2]
        hlt=le_lt(hle,lt_le(add_pos_left(a,pa0),fits))
        def larger(m,lm,eq):
            pm=factor_bounds(pn,eq)[1]
            mn=multiple(m,h,n,combine(eq,pa(12,h,m)))
            low=hyp(LE(m,O))
            nle=left(flip(eq),right(pa(10,h),D.times_l(ph,low)))
            big=prove_by_contra(low.f,hlt,nle)
            def got(_,e):
                identity=combine(eq,lift(flip(e),lambda v:mul(h,v)),norm(mul(h,twice(k)),mul(twice(h),k)))
                return multiple(twice(h),k,n,identity)
            return even(m,mn,big,got)
        divisible=read_div(hn,larger)
        v=V(2280)
        data=hyp(common(twice(a),v))
        vn,va=split(data)
        def cap(big):
            def halves(lk,eq):
                kn=dtrans(k,v,n,multiple(k,twice(O),v,combine(flip(eq),norm(twice(k),mul(k,twice(O))))),vn)
                def half_a(u,_,old):
                    same=combine(norm(mul(twice(O),a),twice(a)),old,lift(flip(eq),lambda j:mul(j,u)),
                               norm(mul(twice(k),u),mul(twice(O),mul(k,u))))
                    return multiple(k,u,a,cancel(twice_pos(pa(6)),same))
                ka=read_div(va,half_a)
                low=law(maxh,k,under(le_div(pn,kn)),pair(kn,ka))
                return left(eq,plus_bounds(low,low))
            return even(v,vn,big,halves)
        small=le_le(le1(ph),D.in_sum(h,h))
        small=le_le(hyp(LE(v,O)),small)
        # One case split on whether this common divisor exceeds one.
        high=OR(LT(O,v),LE(v,O))
        bound=cases(fact(high,line('or',identity(LT(O,v)),LT(O,v),LE(v,O))),cap(hyp(LT(O,v))),small)
        mx=intro_all([(v,suc(n))],intro(data.f,bound))
        rep=combine(lift(ad,twice),norm(twice(mul(h,d)),mul(twice(h),d)))
        return close([n,a,h,d],[dn,pa0,fa,fits],pack(twice_pos(ph),divisible,rep,mx))
    doubled=twice_width()
    old=derive_all()
    total,uniq,period,lifts,link,exact,join,shift=split(old,8)
    def formula_read():
        fixed=hyp(row(l,d,h,t,col))
        impl=hyp(read(a,l,t))
        def reduce(li,lj,entry):
            same0,seen=split(entry)
            eq0,eq1=split(law(unique,n,a,h,d,i,j,dn,fa,same0))
            return rw(flip(eq1),lambda v:row(l,v,h,t,col),rw(flip(eq0),lambda v:row(l,j,v,t,col),seen))
        one=intro(impl.f,wrap_ex(impl,[i,j],reduce))
        _,_,lh,ld=factor_bounds(pa0,ad)
        two=intro(fixed.f,intro_exists(impl.f,[(h,under(lh)),(d,under(ld))],pair(fa,fixed)))
        return close([n,a,h,d,l,t,col],[dn,pa0,fa],pair(one,two))
    fixed=formula_read()
    def transport(one,mid,two):
        f,g=split(one)
        left,right=split(mid)
        r,s=split(two)
        _,a0,_=W.expr[f.f]
        _,a1,_=W.expr[r.f]
        return pair(intro(-a0,use(s,use(left,use(f,hyp(-a0))))),
                    intro(-a1,use(g,use(right,use(r,hyp(-a1))))))
    def interval():
        fit=hyp(LE(twice(a),n))
        twiceface=law(doubled,n,a,h,d,dn,pa0,fa,fit)
        def read2(t):return law(fixed,n,twice(a),twice(h),d,l,t,col,dn,twice_pos(pa0),twiceface)
        def read1(l):return law(fixed,n,a,h,d,l,t,col,dn,pa0,fa)
        pointwise=law(join,l,d,h,t,col,ph)
        A,B=read(twice(a),l,t),read(twice(a),l,add(t,h))
        C,D0=read(a,l,t),read(a,add(l,a),t)
        first,second=read2(t),read2(add(t,h))
        left=read1(l)
        right=read1(add(l,a))
        loc=combine(lift(ad,lambda x:add(l,x)),lift(pa(12,h,d),lambda x:add(l,x)))
        right=rw(loc,lambda i:iff(D0,row(i,d,h,t,col)),right)
        def flip0(flag):
            first0,second0=split(hyp(D.data(pointwise)[flag]))
            res=pair(transport(first,first0,right if flag else left),
                     transport(second,second0,left if flag else right))
            other=AND(iff(A,C),iff(B,D0)) if flag else AND(iff(A,D0),iff(B,C))
            return ors(res,other,not flag)
        result=cases(pointwise,flip0(0),flip0(1))
        return close([n,a,h,d,l,t,col],[dn,pa0,fa,fit],result)
    joined=interval()
    def range_proof():
        goal=Bex(x,a,iff(read(a,l,t),R(add(l,x),col)))
        def param(lh,ld,shape):
            ph,_,rep,_=split(shape,4)
            pd=factor_bounds(pa0,rep)[1]
            def reduce(lr,hit):
                high=D.H(combine(pa(12,d,h),flip(rep)),D.mul_l(pd,lr))
                roweq=law(exact,d,h,l,t,col,y,ph,hit)
                af,bf=split(law(fixed,n,a,h,d,l,t,col,dn,pa0,shape))
                a0,b0=split(roweq)
                right=R(add(l,mul(d,y)),col)
                left=read(a,l,t)
                same=pair(intro(left,use(a0,use(af,hyp(left)))),intro(right,use(bf,use(b0,hyp(right)))))
                return give(goal,mul(d,y),high,same)
            return get(law(total,h,t,ph),y,reduce)
        return close([n,a,l,t,col],[dn,pa0],wrap_ex(law(exists,n,a,dn,pa0),[h,d],param))
    inside=range_proof()
    def endpoints():
        def unit(lx,data):
            up=D.from_succ(x,Z,D.H(flip(one_l0),lx))
            eq=combine(lift(D.anti(up,pa(5,x)),lambda y:add(l,y)),pa(1,l))
            return rw(eq,lambda i:iff(read(O,l,t),R(i,col)),data)
        one_l0=combine(pa(3,Z,O),pa(1,O))
        unit=close([n,l,t,col],[dn],get(law(inside,n,O,l,t,col,dn,pa(6)),x,unit))
        def constant(yes):
            flag=R(z,col) if yes else -R(z,col)
            test=hyp(Ball(z,n,flag))
            def full(lx,data):
                eq=combine(pa(3,Z,x),pa(1,x))
                plain=rw(eq,lambda j:iff(read(n,Z,t),R(j,col)),data)
                source=inst(test,x,lx)
                if yes:return use(proj(plain,1),source)
                target=read(n,Z,t)
                return prove_by_contra(target,use(proj(plain,0),hyp(target)),source)
            return intro(test.f,get(law(inside,n,n,Z,t,col,dn,pn),x,full))
        return unit,close([n,t,col],[dn],pair(constant(False),constant(True)))
    unit,constant=endpoints()
    def rotate():
        ny=hyp(red(n,t,y))
        def param(lh,ld,shape):
            ph,hn,_,_=split(shape,4)
            def got(m,lm,eq):
                periodic=law(shift,n,m,l,d,h,z,t,y,col,ph,eq,ny)
                def fix(v):return law(fixed,n,a,h,d,l,v,col,dn,pa0,shape)
                return transport(fix(add(z,t)),periodic,fix(add(z,y)))
            return read_div(hn,got)
        return close([n,a,l,z,t,y,col],[dn,pa0,ny],
                wrap_ex(law(exists,n,a,dn,pa0),[h,d],param))
    rotated=rotate()
    def digit_sum():
        from leanless.tiny import decide
        fit=hyp(LE(twice(a),n))
        A,B=read(twice(a),l,t),read(twice(a),l,add(t,h))
        C,D0=read(a,l,t),read(a,add(l,a),t)
        def value(p,b):return AND(IF(p,EQ(b,O)),IF(-p,EQ(b,Z)))
        result=law(joined,n,a,h,d,l,t,col,dn,pa0,fa,fit)
        digits=[hyp(value(p,b)) for p,b in zip([A,B,C,D0],[i,j,x,y])]
        def equal(eq,p0,p1):
            yes,no=split(eq)
            prop=-W.expr[yes.f][1]
            def positive(g):
                return trans(use(proj(p0,0),g),flip(use(proj(p1,0),use(yes,g))))
            def negative(g):
                pp=-W.expr[no.f][1]
                absent=prove_by_contra(pp,use(no,hyp(pp)),g)
                return trans(use(proj(p0,1),g),flip(use(proj(p1,1),absent)))
            return decide(prop,positive,negative)
        def orient(flag):
            a0,a1=split(hyp(D.data(result)[flag]))
            same=P.both(equal(a0,digits[0],digits[2+flag]),equal(a1,digits[1],digits[3-flag]),add)
            return trans(same,pa(3,y,x)) if flag else same
        return close([n,a,h,d,l,t,col,i,j,x,y],[dn,pa0,fa,fit,*digits],
                 cases(result,orient(0),orient(1)))
    digits=digit_sum()
    earlier=pack(exists,unique,doubled,fixed,joined,inside,unit,constant,rotated,digits)
    if not extended:return earlier
    # The two choices of old translation work for every sample column.
    # Their ordering depends on the label, never on a sampled bit.
    v,r0,u0,u1,s0,s1,l1,a1,e0,e1=vs(2290,10)
    def split_shift():
        pv=hyp(LT(Z,v))
        length=hyp(EQ(n,mul(twice(v),m)))
        rem=hyp(red(v,s0,r0))
        ls=hyp(LT(s0,n))
        def signal(u):return read(a,l,add(z,u))
        left=signal(s0)
        right=read(a,l,add(add(z,v),s0))
        form0=some([(u0,n),(u1,n)],conj(red(twice(v),u0,r0),red(twice(v),u1,add(v,r0)),
                    All([z,col],swapped(left,right,signal(u0),signal(u1)))))
        def choose(l1,turn):
            pos=law(link,n,m,v,s0,r0,s1,pv,length,rem,turn)
            switch=law(rotated,n,a,l,z,add(s0,v),s1,col,dn,pa0,turn)
            moved=norm(add(z,add(s0,v)),add(add(z,v),s0))
            switch=rw(moved,lambda j:iff(read(a,l,j),signal(s1)),switch)
            trivial=pair(intro(left,hyp(left)),intro(left,hyp(left)))
            def half(flag):
                one,two=split(hyp(D.data(pos)[flag]))
                src0,src1=(s1,s0) if flag else (s0,s1)
                lo,hi=(l1,ls) if flag else (ls,l1)
                low,high=(two,one) if flag else (one,two)
                other=AND(iff(left,signal(s1)),iff(right,left))
                branch=ors(pair(trivial,switch),other,not flag)
                data=pack(low,high,gens([z,col],branch))
                return intro_exists(form0,[(src0,lo),(src1,hi)],data)
            return cases(pos,half(0),half(1))
        answer=get(law(total,n,add(s0,v),pn),s1,choose)
        return close([n,a,l,v,m,s0,r0],[dn,pa0,pv,length,ls,rem],answer)
    split_one=split_shift()
    def extremes():
        lo=hyp(LT(s0,n))
        hit=hyp(red(n,s0,r0))
        zero=V(2200)
        z0=combine(flip(pa(1,s0)),pa(3,s0,Z),lift(flip(pa(9,n)),lambda w:add(w,s0)))
        self=pair(lo,give(Bex(zero,suc(s0),EQ(s0,code(n,zero,s0))),Z,at(D.zgt,s0),z0))
        start=law(uniq,n,s0,s0,r0,pn,self,hit)
        top=pair(pa(6),give(Bex(zero,suc(s0),EQ(s0,code(O,zero,Z))),
                   s0,at(D.gt,s0),combine(flip(one_l(s0)),flip(pa(1,mul(O,s0))))))
        return close([n,s0,r0],[dn,lo,hit],start),gen(s0,top)
    initial,final=extremes()
    # Injective packing with a reserved odd copy for the companion shift.
    def address(l,a,s,e):
        return code(twice(O),code(suc(n),code(n,s,l),a),e)
    def limits():
        ln,ar,ls,le=map(hyp,[LT(l,n),LT(a,suc(n)),LT(s0,n),LT(e0,twice(O))])
        def join0(D0,i,j,limit,p0,li,lj):
            hi=D.under(D0,code(D0,i,j),p0,i,j,lj,refl(code(D0,i,j)))[1]
            return lt_le(hi,D.times_l(p0,D.discard(i,limit,li)))
        n2=P.square(n)
        t0=join0(n,s0,l,n,pn,ls,ln)
        t1=join0(suc(n),code(n,s0,l),a,n2,at(D.zgt,n),t0,ar)
        t2=join0(twice(O),code(suc(n),code(n,s0,l),a),e0,mul(suc(n),n2),twice_pos(pa(6)),t1,le)
        upper=derive(mul(twice(O),mul(suc(n),n2)),twice(twice(mul(n,n2))),
                    P.scale(twice(n2),le1(pn)))
        amount=lt_le(t2,upper)
        plain=twice(add(mul(l,suc(n)),a))
        return close([n,l,a,s0,e0],[dn,ln,ar,ls,le],pack(amount,
            norm(address(l,a,Z,Z),plain),norm(address(l,a,Z,O),suc(plain))))
    bound=limits()
    def injective():
        ln,ar,le,l2,a2,e2=map(hyp,[LT(l,n),LT(a,suc(n)),LT(e0,twice(O)),
                                       LT(l1,n),LT(a1,suc(n)),LT(e1,twice(O))])
        h0=address(l,a,s0,e0)
        match=hyp(EQ(h0,address(l1,a1,s1,e1)))
        def peel(d,p,u,r,v,s,l0,l1,eq):
            return amp.identify(d,code(d,u,r),p,u,r,v,s,l0,l1,refl(code(d,u,r)),eq)
        v0,v1=code(n,s0,l),code(n,s1,l1)
        w0,w1=code(suc(n),v0,a),code(suc(n),v1,a1)
        rw0,eqe=peel(twice(O),twice_pos(pa(6)),w0,e0,w1,e1,le,e2,match)
        rv0,eqa=peel(suc(n),at(D.zgt,n),v0,a,v1,a1,ar,a2,rw0)
        eqs,eql=peel(n,pn,s0,l,s1,l1,ln,l2,rv0)
        return close([n,l,a,s0,e0,l1,a1,s1,e1],[dn,ln,ar,le,l2,a2,e2,match],pack(eql,eqa,eqs,eqe))
    return pack(earlier,split_one,initial,final,bound,injective())




if __name__=='__main__':
    sys.setrecursionlimit(50000)
    name='positions' if 'positions' in sys.argv else 'widths'
    setup('certs/narrow/'+name+'.lk')
    W.subst_lemma=cache(W.subst_lemma)
    P.init()
    th=proof(name=='positions')
    W.finish(th)
    print(name,W.total_lines)

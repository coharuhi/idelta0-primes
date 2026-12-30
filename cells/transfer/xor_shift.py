"""Count through an XOR shift by splitting a dyadic interval in half.
No labels, coded permutations, or lists of counts are used.
"""
from prefix_edit import dy
from row_pair import iff, together, reverse, negated
from short import *
from reading import move_index
import blocks as bl


def pos_product(pos,e):
    """Recover positivity of both factors in u*v=n when n>0."""
    term,n=D.data(e)
    _,u,v=W.expr[term]
    def part(x,y,eq):
        ifzero=combine(flip(eq),lift(flip(hyp(EQ(W.Z,x))),lambda r:mul(y,r)),pa(9,y))
        bad=H(ifzero,pos)
        return caseZero(x,lambda _:absurd(bad,pa(15,W.Z),LT(W.Z,x)),lambda pos:pos)
    return part(u,v,trans(pa(12,v,u),e)),part(v,u,e)


def both_true(p,q):return pair(intro(p.f,q),intro(q.f,p))


def both_false(p,q):return negated(both_true(p,q))


def halve_eq(e):
    # e has the form 2*a=2*b in multiplicative notation.
    pos=at(D.zgt,W.O)
    return D.anti(cancel_times(pos,same_le(e)),cancel_times(pos,same_le(flip(e))))


class Bits:
    def __init__(self,C):
        self.C=C
        self.norm=C.norm
        self.two=twice(W.O)
        self.pos=at(D.zgt,W.O)
        self.use_binary()
        self.exist=D.digit_exists()
        self.unique=D.digit_unique()

    def use_binary(self):
        bl.tmp,bl.x=V(7201),V(7202)
        bl.B,D.pb=self.two,self.pos

    def bit(self,x,p):
        # The table generator also constructs radix-16 reads. Freeze both
        # the base and the binder here when building a comparison formula.
        q=V(7201)
        odd=add(mul(self.two,q),W.O)
        return Bex(q,suc(x),AND(LE(mul(p,odd),x),LT(x,mul(p,suc(odd)))))

    def condition(self,m,x,y,p):
        return iff(iff(self.bit(x,p),self.bit(y,p)),-self.bit(m,p))

    def xor(self,n,m,x,y):
        p,q=vs(7203,2)
        return every([(p,n),(q,suc(n))],IF(EQ(mul(p,q),n),self.condition(m,x,y,p)))

    def step_factor(self,n,dyn,p,q,lp,lq,product_eq):
        """For p*q=n with p<n and dyadic n, q is even."""
        pn,even=split(dyn)
        pp,pq=pos_product(pn,product_eq)
        le=hyp(LE(q,W.O))
        too_big=L(flip(pa(10,p)),lp)
        too_small=left(product_eq,D.times_l(pp,le))
        large=prove_by_contra(le.f,too_big,too_small)
        rule=many(even,(q,lq),(p,lt_trans(lp,next_gt(n))))
        return apply(rule,trans(pa(12,q,p),product_eq),large)

    def half(self,r,pr,parent):
        """Downward closure of the divisor criterion."""
        n=twice(r)
        a,b=vs(240,2)
        la,lb,e,gt=given([LT(a,suc(r)),LT(b,suc(r)),EQ(mul(a,b),r),LT(W.O,a)])
        ra=le_le(D.from_succ(a,r,la),D.in_sum(r,r))
        rb=self.C.adj(plus_bounds(D.from_succ(b,r,lb),D.from_succ(b,r,lb)),twice(b),n)
        case=many(proj(parent,1),(a,D.bounded_succ(ra)),(twice(b),D.bounded_succ(rb)))
        same=trans(pa(14,a,b,b),lift(e,twice))
        res=apply(case,same,gt)
        return check(dy(r),pair(pr,intro_all([(a,suc(r)),(b,suc(r))],intros([e.f,gt.f],res))))

    def even_preserves(self,x,p,pp,r,u,e):
        """If r=p*(2u), adding r preserves the bit at place p."""
        v,q=vs(7205,2)
        x1=add(r,x)
        def from_digit(lv,rd):
            def move(_,original):
                low,high=split(original)
                a=add(mul(self.two,q),v)
                b=add(mul(self.two,add(u,q)),v)
                def ends(a,b):
                    return trans(lift(e,lambda k:add(k,mul(p,a))),
                                 self.norm(add(mul(p,twice(u)),mul(p,a)),mul(p,b)))
                lo=left(ends(a,b),D.plus_l(r,low))
                hi=H(ends(suc(a),suc(b)),D.add_l(r,high))
                return D.make_digit(x1,p,v,add(u,q),pp,lo,hi)
            shifted=get(rd,q,move)
            def way(a,b,ra,rb):
                z=self.bit(a,p)
                eq=apply(at(self.unique,p,a,v,W.O),pp,lv,next_gt(W.O),ra,hyp(z))
                return intro(z,rw(eq,lambda s:bl.slot(b,p,s),rb))
            return pair(way(x,x1,rd,shifted),way(x1,x,shifted,rd))
        return get(law(self.exist,p,x,pp),v,from_digit)

    def top(self,r,x,pr,lx,upper):
        t=add(r,x) if upper else x
        digit=W.O if upper else W.Z
        val=self.norm(t,add(mul(r,digit),x))
        info=D.from_rem(t,r,digit,pr,lx,val)
        if upper:return info
        bit=self.bit(x,r)
        eq=apply(at(self.unique,r,x,W.Z,W.O),pr,self.pos,next_gt(W.O),info,hyp(bit))
        return prove_by_contra(bit,L(eq,pa(6)),pa(15,W.O))

    def unit(self,m):
        p,q=vs(7203,2)
        lp=hyp(LT(p,W.O))
        e=hyp(EQ(mul(p,q),W.O))
        pp,_=pos_product(pa(6),e)
        bad=lt_le(lp,one_le(pp))
        impossible=absurd(bad,pa(15,p),self.condition(m,W.Z,W.Z,p))
        return check(self.xor(W.O,m,W.Z,W.Z),intro_all(
            [(p,W.O),(q,suc(W.O))],intro(e.f,impossible)))

    def extend(self,m,r,x,y,parent,child,lx,ly,lower,mask,left_side,right_side):
        """One low-pair match becomes a match in the prescribed halves."""
        n=twice(r)
        p,q=vs(7203,2)
        u,v=vs(7215,2)
        lp,lq,e=given([LT(p,n),LT(q,suc(n)),EQ(mul(p,q),n)])
        xx=add(r,x) if left_side else x
        yy=add(r,y) if right_side else y
        dest=self.condition(m,xx,yy,p)
        pr=proj(child,0)
        def last(eq):
            a=self.top(r,x,pr,lx,left_side)
            b=self.top(r,y,pr,ly,right_side)
            if left_side==right_side:
                equal=both_true(a,b) if left_side else both_false(a,b)
                result=both_true(equal,mask)
            else:
                matched=iff(self.bit(xx,r),self.bit(yy,r))
                way=proj(hyp(matched),0 if left_side else 1)
                no=prove_by_contra(matched,use(way,a if left_side else b),b if left_side else a)
                result=both_false(no,mask)
            return rw(flip(eq),lambda t:self.condition(m,xx,yy,t),result)
        def factor(_,doubling):
            raw=combine(self.norm(mul(self.two,mul(p,u)),mul(p,twice(u))),
                        lift(doubling,lambda z:mul(p,z)),e,self.norm(n,mul(self.two,r)))
            eu=halve_eq(raw)
            pp,pu=pos_product(pr,eu)
            le=right(trans(pa(12,u,p),eu),D.factor(pu,p))
            lu=D.bounded_succ(right(eu,D.factor(pp,u)))
            def earlier(small):
                previous=use(many(lower,(p,small),(u,lu)),eu)
                def lift_low(_,ev):
                    multiple=trans(flip(eu),lift(flip(ev),lambda t:mul(p,t)))
                    def low(t,raised):
                        if raised:return self.even_preserves(t,p,pp,r,v,multiple)
                        eq=self.bit(t,p)
                        implication=intro(eq,hyp(eq))
                        return pair(implication,implication)
                    A=low(x,left_side)
                    B=low(y,right_side)
                    old=iff(self.bit(x,p),self.bit(y,p))
                    new=iff(self.bit(xx,p),self.bit(yy,p))
                    up=together(together(reverse(A),hyp(old)),B)
                    down=together(together(A,hyp(new)),reverse(B))
                    return together(pair(intro(new,down),intro(old,up)),previous)
                return get(self.step_factor(r,child,p,u,small,lu,eu),v,lift_low)
            return with_le(le,earlier,last)
        answer=get(self.step_factor(n,parent,p,q,lp,lq,e),u,factor)
        return check(self.xor(n,m,xx,yy),intro_all([(p,n),(q,suc(n))],intro(e.f,check(dest,answer))))

    def blocks(self):
        """Prove all four ways to extend a pair at once."""
        m,r,x,y=vs(7217,4)
        top=self.bit(m,r)
        parent=hyp(dy(twice(r)))
        child=hyp(dy(r))
        lx,ly,low=given([LT(x,r),LT(y,r),self.xor(r,m,x,y)])
        def one(l,r0):
            chosen=top if l!=r0 else -top
            result=self.extend(m,r,x,y,parent,child,lx,ly,low,hyp(chosen),l,r0)
            return intro(chosen,result)
        cases4=pack(*[one(l,r0) for l in (False,True) for r0 in (False,True)])
        return close([m,r,x,y],[parent,child,lx,ly,low],cases4)

    def split_length(self,s,parents,larger):
        ly=lt_trans(larger,next_gt(s))
        cut_half=many(proj(parents,1),(s,next_gt(s)),(W.O,ly))
        return apply(cut_half,pa(10,s),larger)

    def halve(self,s,r,large,e):
        pr=caseZero(r,lambda z:absurd(H(trans(flip(e),trans(lift(flip(z),twice),pa(1,W.Z))),large),
                                      pa(5,W.O),LT(W.Z,r)),lambda x:x)
        return pr,H(e,add_pos_left(r,pr))


class Transfer:
    """Compare F(a+s)-F(a) with G(b+s)-G(b) for arbitrary offsets."""
    def __init__(self,C,bits,count,limit=None):
        self.C,self.bits,self.count=C,bits,count
        self.n=V(7238)
        self.fits=hyp(LE(self.n,C.below() if limit is None else limit))
        self.m,self.src,self.dst=vs(7221,3)
        self.F,self.G=self.origin(self.src),self.target(self.dst)
        self.f=Indicator(C,lambda x:self.source(self.src,x))
        self.g=Indicator(C,lambda x:self.reached(self.dst,x))
        self.blocks=bits.blocks()
        self.a,self.b=vs(7224,2)
        self.x,self.y=vs(7226,2)
        self.values=vs(7228,4)
        self.box=vs(7232,2)

    def origin(self,src):return self.count(src)
    def source(self,src,x):return probe(self.C,src,x)
    def target(self,dst):return self.count(dst)
    def reached(self,dst,x):return probe(self.C,dst,x)
    def move_target(self,eq,value):return move_index(self.G,eq,value)

    def hypothesis(self,s,a,b):
        x,y=self.x,self.y
        sides=[self.bits.xor(s,self.m,x,y),self.source(self.src,add(a,x))]
        return every([(x,s),(y,s)],chain(*sides,self.reached(self.dst,add(b,y))))

    def points(self,n,m,src,dst):
        x,y=self.x,self.y
        return every([(x,n),(y,n)],chain(self.bits.xor(n,m,x,y),self.source(src,x),self.reached(dst,y)))

    def readings(self,s):
        a,b=self.a,self.b
        terms=[(self.F,a),(self.F,add(a,s)),(self.G,b),(self.G,add(b,s))]
        return [col.given(i,t) for (col,i),t in zip(terms,self.values)]

    def interval(self,s):
        n,a,b=self.n,self.a,self.b
        A,U,B,V=self.values
        args=[(a,suc(n)),(b,suc(n))]
        inputs=[LE(add(a,s),n),LE(add(b,s),n),self.hypothesis(s,a,b)]
        return every(args,chain(*inputs,schema(self.readings(s),LE(add(U,B),add(V,A)))))

    def one(self,s,e,la,lb,point):
        a,b=self.a,self.b
        A,U,B,V=self.readings(s)
        def last(C,start,lim,end):
            eq=lift(flip(e),lambda y:add(start,y))
            below=lt_le(next_gt(start),left(eq,lim))
            v,l,g=end
            whole=rw(eq,lambda i:C.graph(i,v),g)
            return below,(v,l,whole)
        la0,U0=last(self.F,a,la,U)
        lb0,V0=last(self.G,b,lb,V)
        zero=W.Z
        pos=H(e,pa(6))
        low=rw(e,lambda t:self.bits.xor(t,self.m,zero,zero),self.bits.unit(self.m))
        h=use(many(point,(zero,pos),(zero,pos)),low)
        def steps(P0,Q0,le):
            lhs=self.F.step(a,lt_le(la0,self.fits),U0,A,P0)
            rhs=self.G.step(b,lt_le(lb0,self.fits),V0,B,Q0)
            return self.C.derive(add(U[0],B[0]),add(V[0],A[0]),
                                 same_le(lhs),same_le(flip(rhs)),le)
        def hit(p):
            first=rw(flip(pa(1,a)),lambda j:self.source(self.src,j),p)
            second=rw(pa(1,b),lambda j:self.reached(self.dst,j),use(h,first))
            return steps(self.f.value(a,p),self.g.value(b,second),pa(15,W.O))
        def miss(p):
            return self.g.pick(b,lambda q:steps(self.f.value(a,p),q,pa(5,q[0])))
        return decide(self.f.pred(a),hit,miss)

    def subdivide(self,s,r,eq,dy0,smaller,la,lb,point):
        a,b,n=self.a,self.b,self.n
        x,y,m=self.x,self.y,self.m
        A,U,B,V=self.readings(s)
        pr,lr=self.bits.halve(s,r,hyp(LT(W.O,s)),eq)
        # Work with the two half-open intervals on each side.
        top=rw(flip(eq),dy,dy0)
        child=self.bits.half(r,pr,top)
        lower=smaller(r,lr,child)
        sizes=rw(flip(eq),lambda length:self.hypothesis(length,a,b),point)
        lx,ly,matched=given([LT(x,r),LT(y,r),self.bits.xor(r,m,x,y)])
        pairs=split(law(self.blocks,m,r,x,y,top,child,lx,ly,matched),4)
        def position(x,right):return add(r,x) if right else x
        def inside(x,lx,right):
            return D.add_l(r,lx) if right else lt_trans(lx,add_pos_left(r,pr))
        def bounds(base,last):
            end=add(add(base,r),r)
            toend=trans(pa(2,base,r,r),lift(eq,lambda t:add(base,t)))
            low=le_le(D.plus_l(base,weak_lt(lr)),last)
            high=left(flip(toend),last)
            return low,high,toend
        low_l,high_l,ea=bounds(a,la)
        low_r,high_r,eb=bounds(b,lb)
        end_l=move_index(self.F,flip(ea),U)
        end_r=self.move_target(flip(eb),V)
        def both(X,Y):
            def direction(left,right,mask):
                # Translate local indices into the two parent intervals.
                xx,yy=position(x,left),position(y,right)
                p=use(pairs[2*int(left)+int(right)],mask)
                test=use(many(sizes,(xx,inside(x,lx,left)),(yy,inside(y,ly,right))),p)
                aa,bb=add(a,r) if left else a,add(b,r) if right else b
                src=self.source(self.src,add(aa,x))
                item=rw(pa(2,a,r,x),lambda t:self.source(self.src,t),hyp(src)) if left else hyp(src)
                out=use(test,item)
                if right:out=rw(flip(pa(2,b,r,y)),lambda t:self.reached(self.dst,t),out)
                valid=intro_all([(x,r),(y,r)],intros([matched.f,src],out))
                before=D.bounded_succ(low_l) if left else hyp(LT(a,suc(n)))
                after=D.bounded_succ(low_r) if right else hyp(LT(b,suc(n)))
                p0=apply(many(lower,(aa,before),(bb,after)),
                         high_l if left else low_l,high_r if right else low_r,valid)
                return take(p0,*((X,end_l) if left else (A,X)),*((Y,end_r) if right else (B,Y)))
            def align(mask,swap):
                first=direction(False,swap,mask)
                second=direction(True,not swap,mask)
                return self.C.derive(add(U[0],B[0]),add(V[0],A[0]),first,second)
            return decide(self.bits.bit(m,r),lambda p:align(p,True),lambda p:align(p,False))
        return read([(self.F,add(a,r),self.box[0]),(self.G,add(b,r),self.box[1])],both)

    def compare(self):
        k,s,r=vs(7234,3)
        n=self.n
        def item(s):return IF(dy(s),self.interval(s))
        def inv(b):return Ball(s,b,item(s))
        base=intro_all([(s,W.Z)],absurd(hyp(LT(s,W.Z)),pa(5,s),item(s)))
        below=hyp(LT(s,suc(k)))
        parent=hyp(dy(s))
        a,b=self.a,self.b
        la,lb,point=given([LE(add(a,s),n),LE(add(b,s),n),self.hypothesis(s,a,b)])
        def smaller(r,lr,child):
            lt=lt_le(lr,D.from_succ(s,k,below))
            return use(inst(hyp(inv(k)),r,lt),child)
        def large(gt):
            def half(_,e):return self.subdivide(s,r,e,parent,smaller,la,lb,point)
            return get(self.bits.split_length(s,parent,gt),r,half)
        def impossible(low):
            bad=lt_le(low,one_le(proj(parent,0)))
            A,U,B,V=self.values
            return absurd(bad,pa(15,s),LE(add(U,B),add(V,A)))
        result=tri(W.O,s,large,lambda e:self.one(s,e,la,lb,point),impossible)
        row=claim(self.readings(s),result)
        whole=intro_all([(a,suc(n)),(b,suc(n))],intros([la.f,lb.f,point.f],row))
        step=intro_all([(s,suc(k))],intro(parent.f,check(self.interval(s),whole)))
        main=induction(k,inv(k),base,step)
        full=inst(at(main,suc(n)),n,next_gt(n))
        return use(full,hyp(dy(n)))

    def lemma(self):
        n,m,src,dst=self.n,self.m,self.src,self.dst
        x,y=self.x,self.y
        zero=W.Z
        point=hyp(self.points(n,m,src,dst))
        lx,ly,matched,p=given([LT(x,n),LT(y,n),self.bits.xor(n,m,x,y),self.source(src,add(zero,x))])
        raw=rw(eq0(x),lambda t:self.source(src,t),p)
        hit=apply(many(point,(x,lx),(y,ly)),matched,raw)
        adjusted=rw(flip(eq0(y)),lambda t:self.reached(dst,t),hit)
        valid=intro_all([(x,n),(y,n)],intros([matched.f,p.f],adjusted))
        below=at(D.zgt,n)
        fits=left(flip(eq0(n)),pa(15,n))
        at_zero=apply(many(self.compare(),(zero,below),(zero,below)),fits,fits,valid)
        a,u,b,v=self.values
        U,V=self.F.given(n,u),self.G.given(n,v)
        def result(A,B):
            le=take(at_zero,A,move_index(self.F,flip(eq0(n)),U),B,self.move_target(flip(eq0(n)),V))
            return self.C.derive(u,v,le,same_le(self.F.zero(A)),same_le(flip(self.G.zero(B))))
        le=read([(self.F,zero,a),(self.G,zero,b)],result)
        return close([n,m,src,dst],[self.fits,dy(n),point],claim([U,V],le))


def prove(C):
    k=V(7237)
    laws=C.sum('shifted row',[k],pa(15,C.below()),Indicator(C,lambda i:R(k,i)))
    pairs=Transfer(C,Bits(C),C.family(laws))
    return pair(laws,pairs.lemma())


if __name__=='__main__':export(prove,*sys.argv[1:])

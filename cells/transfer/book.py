"""Pack one digit at every log-indexed position, using the existing LK
prefix for the logarithm. No clock or array axiom is added to the checker.
"""
from design import *
import blocks as bl


def log_prefix(path):
    # These are locations in inputs/capacity.lk.xz, not new axioms.
    # The strict checker checks this prefix again and all subsequent cuts.
    offset=W.proofs
    nodes=[0]
    with open(path) as src:
        for row in src:
            tag,*words=row.split()
            args=list(map(int,words))
            if tag in ('0','1','v','+','*','=','<','R','|','E'):
                assert tag!='R'
                nodes.append(W.syntax(tag,*args) if tag=='v' else
                             W.syntax(tag,*(nodes[x] if x>0 else -nodes[-x] for x in args)))
            else:
                arity={'id':0,'eq':0,'refl':0,'pa':0,'ind':0,'all':1,'ex':1,
                       'w':1,'c':1,'or':1,'and':2,'cut':2}[tag]
                # setup() has already emitted a few steps.
                start=1 if tag=='pa' else arity
                before=[z+offset for z in args[:arity]]+args[arity:start]
                k=W.line(tag,*before,*(nodes[x] if x>0 else -nodes[-x] for x in args[start:]))
                if k-offset==126632:break
    assert k-offset==126632
    def graph(s,i):
        return W.sub(W.sub(nodes[667],V(1310),s),V(1311),i)
    x,i,j=vs(1310,3)
    unique=A(j,IF(graph(x,j),EQ(j,i)))
    goal=A(x,IF(LT(W.Z,x),Bex(i,x,AND(graph(x,i),unique))))
    assert goal==-nodes[708]
    x,i=vs(1440,2)
    laws=AND(graph(W.O,W.Z),All([x,i],IF(graph(x,i),
             AND(graph(twice(x),suc(i)),graph(suc(twice(x)),suc(i))))))
    return graph,fact(goal,offset+62545),fact(laws,offset+126632)


def first(test,bound,witness,found,small,off):
    """Given test(witness) and witness<bound, select the least hit."""
    t,a,b=vs(off,3)
    def somehit(n):return Bex(a,n,test(a))
    def good(x):return AND(test(x),Ball(b,x,-test(b)))
    def target(n):return Bex(a,n,good(a))
    def I(n):return IF(somehit(n),target(n))
    empty=get(hyp(somehit(W.Z)),a,lambda l,_:absurd(l,pa(5,a),target(W.Z)))
    base=intro(somehit(W.Z),empty)
    def earlier(yes):
        old=use(hyp(I(t)),yes)
        return get(old,a,lambda l,g:give(target(suc(t)),a,lt_trans(l,next_gt(t)),g))
    def new(no):
        def hit(l,p):
            bad=give(somehit(t),a,hyp(LT(a,t)),p)
            return cases(use(at(D.last,a,t),l),absurd(bad,no,test(t)),rw(hyp(EQ(a,t)),test,p))
        at_end=get(hyp(somehit(suc(t))),a,hit)
        old=give(somehit(t),b,hyp(LT(b,t)),hyp(test(b)))
        clear=intro_all([(b,t)],prove_by_contra(test(b),old,no))
        return give(target(suc(t)),t,next_gt(t),pair(at_end,clear))
    step=intro(somehit(suc(t)),decide(somehit(t),earlier,new))
    rule=induction(t,I(t),base,step)
    return use(at(rule,bound),give(somehit(bound),witness,small,found))


def first_unique(x,y,f,g):
    a,b=split(f)
    c,d=split(g)
    return tri(x,y,lambda lt:absurd(a,inst(d,x,lt),EQ(x,y)),lambda e:e,
                   lambda lt:absurd(c,inst(b,y,lt),EQ(x,y)))


class Book:
    def __init__(self,path):
        self.log,self.total,laws=log_prefix(path)
        self.unit,self.rec=split(laws)
        self.norm,self.adj,self.derive=setup_normal()
        self.prev=self.predecessor()

    def hit(self,i,s):return AND(LT(W.Z,s),self.log(s,i))

    def place(self,i,s):
        z=V(7012)
        return AND(self.hit(i,s),Ball(z,s,-self.hit(i,z)))

    def same_log(self,s,p,i,a,j,b):
        u=V(7013)
        def unique(_,data):
            rule=proj(data,1)
            return trans(law(rule,i,a),flip(law(rule,j,b)))
        return get(law(self.total,s,p),u,unique)

    def predecessor(self):
        # If s is the first positive integer with logarithm i+1, it is exactly twice
        # the first with logarithm i. Only positive arguments are queried.
        i,s,u,r,k,v=vs(7014,6)
        z=V(7012)
        o,two=W.O,twice(W.O)
        current=hyp(self.place(suc(i),s))
        info,no=split(current)
        ps,lg=split(info)
        goal=Bex(v,s,AND(self.place(i,v),EQ(s,twice(v))))
        def rule(small,lr,e):
            def when_zero(e0):
                less=H(self.norm(add(mul(two,W.Z),two),two),
                       rw(flip(e0),lambda x:LT(s,add(mul(two,x),two)),L(flip(e),D.add_l(mul(two,u),lr))))
                unit=D.anti(D.from_succ(s,o,less),one_le(ps))
                a=rw(unit,lambda q:self.log(q,suc(i)),lg)
                same=self.same_log(o,pa(6),suc(i),a,W.Z,self.unit)
                return absurd(H(same,at(D.zgt,i)),pa(15,W.Z),goal)
            def when_pos(pu):
                def known(_,data):
                    lu=proj(data,0)
                    even,odd=split(law(self.rec,u,k,lu))
                    def get_index(hit,eq):
                        read=rw(flip(eq),lambda t:self.log(t,suc(k)),hit)
                        sk=self.same_log(s,ps,suc(k),read,suc(i),lg)
                        return cancel_left(combine(pa(3,o,k),sk,pa(3,i,o)),k,i)
                    def even_case(er):
                        eq=trans(e,trans(lift(flip(er),lambda t:add(mul(two,u),t)),
                                         self.norm(add(mul(two,u),W.Z),twice(u))))
                        same=get_index(even,eq)
                        yes=pair(pu,rw(same,lambda a:self.log(u,a),lu))
                        l=hyp(LT(z,u))
                        pz,lz=split(hyp(self.hit(i,z)))
                        clash=inst(no,twice(z),H(flip(eq),twice_lt(l)))
                        small=pair(twice_pos(pz),proj(law(self.rec,z,i,lz),0))
                        guard=intro_all([(z,u)],prove_by_contra(self.hit(i,z),small,clash))
                        return give(goal,u,H(flip(eq),add_pos_left(u,pu)),pair(pair(yes,guard),eq))
                    def odd_case(pr):
                        er=D.anti(D.from_succ(r,o,lr),one_le(pr))
                        eq=trans(e,trans(lift(er,lambda t:add(mul(two,u),t)),
                                         self.norm(add(mul(two,u),o),suc(twice(u)))))
                        same=get_index(odd,eq)
                        bad=inst(no,twice(u),H(flip(eq),next_gt(twice(u))))
                        earlier=rw(same,lambda a:self.log(twice(u),suc(a)),even)
                        return absurd(pair(twice_pos(pu),earlier),bad,goal)
                    return caseZero(r,even_case,odd_case)
                return get(law(self.total,u,pu),k,known)
            return caseZero(u,when_zero,when_pos)
        lower=wrap_ex(at(use(at(D.div,two),at(D.zgt,o)),s),[u,r],rule)
        return close([i,s],[current],lower)


class Radix:
    """One-bit or four-bit slots. A length-i prefix stays below (2^i)^width."""
    def __init__(self,book,level):
        assert level in (0,2)
        self.b,self.level=book,level
        self.norm=book.norm
        two=twice(W.O)
        self.rad=two if level==0 else mul(two,mul(two,mul(two,two)))
        self.pos=self.positive(at(D.zgt,W.O))
        self.pos=H(self.norm(self.cap(two),self.rad),self.pos)
        self.use_radix()
        self.unique=D.digit_unique()
        # Establish the polynomial rearrangement once with indeterminates.
        u,k,q,x,v,b=vs(7020,6)
        loc=mul(u,add(mul(b,q),x))
        part=mul(mul(b,u),k)
        new=mul(u,add(mul(b,add(q,mul(k,v))),x))
        self.rearrange=gens([u,k,q,x,v,b],self.norm(add(loc,mul(part,v)),new))

    def use_radix(self):
        bl.B,bl.tmp,D.pb=self.rad,V(7026),self.pos

    def cap(self,s):return squares(s,self.level)

    def positive(self,p):
        for _ in range(self.level):p=product(p,p)
        return p

    def increase(self,l):
        for _ in range(self.level):l=mul_le(l,l)
        return l

    def slot(self,c,u,x):
        # A table formula may mention binary reads inside a radix-16 proof.
        # Build the same formula as blocks.slot without changing bl.B.
        q=V(7026)
        t=add(mul(self.rad,q),x)
        return Bex(q,suc(c),AND(LE(mul(self.cap(u),t),c),LT(c,mul(self.cap(u),suc(t)))))

    def read(self,X,c,j,x):
        u=V(7027)
        return Bex(u,X,AND(self.b.place(j,u),self.slot(c,u,x)))

    def only(self,X,c,j,v,w,lv,lw,A,B):
        u,t=vs(7028,2)
        def one(_,data):
            a,x=split(data)
            def two(_,other):
                b,y=split(other)
                e=first_unique(t,u,b,a)
                fixed=rw(e,lambda k:self.slot(c,k,w),y)
                pos=self.positive(parts(a,[0,0]))
                return apply(at(self.unique,self.cap(u),c,v,w),pos,lv,lw,x,fixed)
            return get(B,t,two)
        return get(A,u,one)

    def collect(self,X,h,px,log,valid,entries,off=7040):
        """entries proves forall j<h exists v<rad valid(j,v)."""
        self.use_radix()
        i,s,c,j,u,k,v,r,a,p,_,q=vs(off,12)
        z,o=W.Z,W.O
        cap,rad,place=self.cap,self.rad,self.b.place
        limit=suc(cap(X))
        def factor(s,u):
            return Bex(k,limit,EQ(cap(s),mul(mul(rad,cap(u)),k)))
        def record(c,j,u):
            return Bex(v,rad,AND(self.slot(c,u,v),valid(j,v)))
        def cell(c,s,j):
            return Bex(u,X,conj(place(j,u),factor(s,u),record(c,j,u)))
        def done(i,s):return Bex(c,cap(s),Ball(j,i,cell(c,s,j)))
        def inv(i):
            return IF(LE(i,h),Ball(s,suc(X),IF(place(i,s),done(i,s))))
        def goal(j,c):
            return Bex(v,rad,AND(self.read(X,c,j,v),valid(j,v)))
        def final(c):return Ball(j,h,goal(j,c))
        target=Bex(c,cap(X),final(c))

        at_zero=hyp(place(z,s))
        empty=intro_all([(j,z)],absurd(hyp(LT(j,z)),pa(5,j),cell(z,s,j)))
        init=give(done(z,s),z,self.positive(parts(at_zero,[0,0])),empty)
        base=intro(LE(z,h),intro_all([(s,suc(X))],intro(at_zero.f,init)))

        hi,small,now=given([LE(suc(i),h),LT(s,suc(X)),place(suc(i),s)])
        li=lt_le(next_gt(i),hi)
        upper=D.from_succ(s,X,small)
        def previous(lr,proof):
            prev,ident=split(proof)  # s = 2r
            same=trans(lift(ident,cap),self.norm(cap(twice(r)),mul(rad,cap(r))))
            pr=self.positive(parts(prev,[0,0]))
            before=use(inst(use(hyp(inv(i)),weak_lt(li)),r,lt_trans(lr,small)),prev)
            def prefix(la,packed):
                def append(lp,data):
                    # a<r^width, p<rad. Write p above a.
                    code=add(mul(cap(r),p),a)
                    _,bound=D.under(cap(r),code,pr,p,a,la,refl(code))
                    below=H(pa(12,cap(r),rad),lt_le(bound,P.scale(cap(r),lt0(lp))))
                    below=H(flip(same),below)
                    def mult(u,pu,x,eq):
                        base=mul(rad,cap(u))
                        small=D.factor(product(self.pos,self.positive(pu)),x)
                        le=le_le(right(flip(eq),small),self.increase(upper))
                        return give(factor(s,u),x,D.bounded_succ(le),eq)
                    def slot(u,lu,pl,fac,x,lx,read,ok,j):
                        hit=give(record(code,j,u),x,lx,pair(read,ok))
                        return give(cell(code,s,j),u,lu,pack(pl,fac,hit))
                    last=mult(r,parts(prev,[0,0]),o,trans(same,flip(pa(10,mul(rad,cap(r))))))
                    digit=D.from_rem(code,cap(r),p,pr,la,refl(code))
                    end=slot(r,lt_le(lr,upper),prev,last,p,lp,digit,data,i)
                    def old(lu,item):
                        pl,fac,rval=split(item,3)
                        pu=parts(pl,[0,0])
                        def multiple(_,eq):
                            factor0=mul(rad,cap(u))
                            # New capacity is rad times the old one.
                            e=trans(same,lift(eq,lambda x:mul(rad,x)))
                            e=trans(e,combine(flip(pa(11,rad,factor0,k)),
                                    lift(pa(12,rad,factor0),lambda x:mul(x,k)),
                                    pa(11,factor0,rad,k)))
                            more=mult(u,pu,mul(rad,k),e)
                            def old_digit(lv,data):
                                oldread,ok=split(data)
                                def quotient(_,bounds):
                                    lo,up=split(bounds)
                                    # Shift both ends of the old half-open interval.
                                    extra=mul(cap(r),p)
                                    def move(x):
                                        f=at(self.rearrange,cap(u),k,q,x,p,rad)
                                        return rw(flip(eq),lambda y:EQ(add(mul(cap(u),add(mul(rad,q),x)),mul(y,p)),
                                                    mul(cap(u),add(mul(rad,add(q,mul(k,p))),x))),f)
                                    code_eq=pa(3,a,extra)
                                    low=right(code_eq,left(move(v),D.add_r(lo,extra)))
                                    # Normalize suc(b*q+v) before and after the shift.
                                    def succ_eq(y):
                                        return lift(pa(2,mul(rad,y),v,o),lambda x:mul(cap(u),x))
                                    high=H(succ_eq(q),up)
                                    high=H(move(suc(v)),L(code_eq,add_lt(high,extra)))
                                    high=H(flip(succ_eq(add(q,mul(k,p)))),high)
                                    rd=D.make_digit(code,cap(u),v,add(q,mul(k,p)),self.positive(pu),low,high)
                                    return slot(u,lu,pl,more,v,lv,rd,ok,j)
                                return get(oldread,q,quotient)
                            return get(rval,v,old_digit)
                        return get(fac,k,multiple)
                    past=get(inst(packed,j,hyp(LT(j,i))),u,old)
                    tail=rw(flip(hyp(EQ(j,i))),lambda x:cell(code,s,x),end)
                    cases0=use(at(D.last,j,i),hyp(LT(j,suc(i))))
                    return give(done(suc(i),s),code,below,intro_all([(j,suc(i))],cases(cases0,past,tail)))
                return get(inst(entries,i,li),p,append)
            return get(before,a,prefix)
        step=get(law(self.b.prev,i,s,now),r,previous)
        step=intro(hi.f,intro_all([(s,suc(X))],intro(now.f,step)))
        rule=use(at(induction(i,inv(i),base,step),h),pa(15,h))
        first_scale=first(lambda x:self.b.hit(h,x),suc(X),X,pair(px,log),next_gt(X),7010)
        def use_top(ls,pl):
            def unpacked(lc,proof):
                def position(lu,body):
                    hit,_,stored=split(body,3)
                    def got(lv,data):
                        rd,ok=split(data)
                        read=give(self.read(X,c,j,v),u,lu,pair(hit,rd))
                        return give(goal(j,c),v,lv,pair(read,ok))
                    return get(stored,v,got)
                entry=get(inst(proof,j,hyp(LT(j,h))),u,position)
                return give(target,c,lt_le(lc,self.increase(D.from_succ(s,X,ls))),
                            intro_all([(j,h)],entry))
            return get(use(inst(rule,s,ls),pl),c,unpacked)
        return get(first_scale,s,use_top)

    def bit(self,X,c,j):
        assert self.level==0
        return self.read(X,c,j,W.O)

    def separate(self,X,h,at_top):
        """Agreement below i forces equal remainders modulo 2^i.
        Keep both dividends fixed when passing to i+1."""
        self.use_radix()
        assert self.level==0
        i,s,x,y,q,t,a,b,j,r,f,g,u,v=vs(7080,14)
        o,z=W.O,W.Z
        def agree(j):
            p,l=self.bit(X,x,j),self.bit(X,y,j)
            return AND(IF(p,l),IF(l,p))
        def box(s):
            return [(x,X),(y,X),(q,X),(t,X),(a,s),(b,s)]
        def I(i):
            return Ball(s,suc(X),IF(self.b.place(i,s),every(box(s),
                    chain(EQ(x,add(mul(s,q),a)),EQ(y,add(mul(s,t),b)),
                          Ball(j,i,agree(j)),EQ(a,b)))))
        ls,lx,ly,lq,lt,la,lb=given([LT(s,suc(X))]+[LT(k,n) for k,n in box(s)])
        ex,ey=given([EQ(x,add(mul(s,q),a)),EQ(y,add(mul(s,t),b))])
        def prove_row(pl,stage,goal):
            inner=intro_all(box(s),intros([ex.f,ey.f,Ball(j,stage,agree(j))],goal))
            return intro_all([(s,suc(X))],intro(pl.f,inner))

        unit=hyp(self.b.place(z,s))
        def zero(l):
            a=D.data(l)[0]
            def positive(p):
                bad=inst(proj(unit,1),o,le_lt(one_le(p),l))
                return absurd(pair(pa(6),self.b.unit),bad,EQ(z,a))
            return caseZero(a,lambda eq:eq,positive)
        base=prove_row(unit,z,trans(flip(zero(la)),zero(lb)))
        now=hyp(self.b.place(suc(i),s))
        allbits=hyp(Ball(j,suc(i),agree(j)))
        def down(lr,proof):
            pl,eq=split(proof)
            pr=parts(pl,[0,0])
            rX=lt_le(lr,D.from_succ(s,X,ls))
            before=use(inst(hyp(I(i)),r,lt_trans(lr,ls)),pl)
            earlier=intro_all([(j,i)],inst(allbits,j,lt_trans(hyp(LT(j,i)),next_gt(i))))
            forward,back=split(inst(allbits,i,next_gt(i)))
            def divide(x,lx,q,a,la,ex,f,u,fn):
                def results(_,lu,e):
                    # a=r*f+u, x=r*(2q+f)+u
                    lo,_=D.under(r,a,pr,f,u,lu,e)
                    less=le_lt(lo,H(trans(eq,self.norm(twice(r),mul(r,self.rad))),la))
                    bad=D.times_l(pr,hyp(LE(self.rad,f)))
                    lf=prove_by_contra(LE(self.rad,f),lt_le(less,bad),pa(15,mul(r,f)))
                    zq=add(mul(self.rad,q),f)
                    big=combine(ex,lift(eq,lambda n:add(mul(n,q),a)),
                                lift(e,lambda n:add(mul(twice(r),q),n)),
                                self.norm(add(mul(twice(r),q),add(mul(r,f),u)),add(mul(r,zq),u)))
                    low,up=D.under(r,x,pr,zq,u,lu,big)
                    bound=le_lt(le_le(D.factor(pr,zq),low),lx)
                    rd=D.make_digit(x,r,f,q,pr,low,up)
                    read=give(self.read(X,x,i,f),r,rX,pair(pl,rd))
                    return fn(lf,lu,e,zq,bound,big,read)
                return wrap_ex(at(use(at(D.div,r),pr),a),[f,u],results)
            def left_side(lf,lu,ea,Q,lQ,bigx,rx):
                def right_side(lg,lv,eb,T,lT,bigy,ry):
                    low=apply(many(before,(x,lx),(y,ly),(Q,lQ),(T,lT),(u,lu),(v,lv)),bigx,bigy,earlier)
                    def high(x,y,f,g,lf,lg,rx,ry,impl):
                        def positive(pos):
                            one=D.anti(D.from_succ(f,o,lf),one_le(pos))
                            yes=use(impl,rw(one,lambda w:self.read(X,x,i,w),rx))
                            return trans(one,self.only(X,y,i,o,g,next_gt(o),lg,yes,ry))
                        return intro(LT(z,f),positive(hyp(LT(z,f))))
                    fg=high(x,y,f,g,lf,lg,rx,ry,forward)
                    gf=high(y,x,g,f,lg,lf,ry,rx,back)
                    same=tri(f,g,lambda l:flip(use(gf,le_lt(pa(5,f),l))),
                             lambda e:e,lambda l:use(fg,le_lt(pa(5,g),l)))
                    return combine(ea,lift(same,lambda w:add(mul(r,w),u)),
                                   lift(low,lambda w:add(mul(r,g),w)),flip(eb))
                return divide(y,ly,t,b,lb,ey,g,v,right_side)
            return divide(x,lx,q,a,la,ex,f,u,left_side)
        step=prove_row(now,suc(i),get(law(self.b.prev,i,s,now),r,down))
        done=use(inst(at(induction(i,I(i),base,step),h),X,next_gt(X)),at_top)
        p=parts(at_top,[0,0])
        def small(x):return self.norm(x,add(mul(X,z),x))
        value=apply(many(done,(x,lx),(y,ly),(z,p),(z,p),(x,lx),(y,ly)),small(x),small(y))
        return intro_all([(x,X),(y,X)],value)

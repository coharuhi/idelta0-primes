"""A single code for all neighbours of a free seed row in primitive LK."""
from book import *
from lookup import table, iff, binary, split_digit


def together(p,q):
    """Compose two equivalences."""
    f,g=split(p)
    h,k=split(q)
    a=-W.expr[f.f][1]
    c=W.expr[h.f][2]
    return pair(intro(a,use(h,use(f,hyp(a)))),intro(c,use(g,use(k,hyp(c)))))


def reverse(p):return pair(proj(p,1),proj(p,0))


class Neighbours:
    def dimensions(self):
        self.X,self.h,self.U,self.w,self.d=vs(1900,5)
        self.A=vs(1905,3)

    def __init__(self,path,design):
        self.b=Book(path)
        self.dimensions()
        self.B=vs(1910,3)
        self.bits=Radix(self.b,0)
        self.words=Radix(self.b,2)
        d,w,U=self.d,self.w,self.U
        self.pd,self.pw,self.top,self.pX,self.log,self.height=given([
            LT(W.Z,d),LT(W.Z,w),self.b.place(w,U),
            LT(W.Z,self.X),self.b.log(self.X,self.h),LE(self.h,mul(d,sq(d)))])
        self.rows,self.width,self.contact=split(law(design,d,w,self.pd,self.pw),3)
        self.separate=self.bits.separate(U,w,self.top)
        self.real=self.patched()

    def meet(self,B,t):return EQ(evaluate(self.A,t),evaluate(B,t))
    def entry(self,x,t):return self.bits.bit(self.U,x,t)

    def background(self,t,z):return R(t,z)
    def beta(self,u):return R(self.w,u)

    def patch(self,B,x,t):
        same=self.meet(B,t)
        return AND(IF(same,self.entry(x,t)),IF(-same,self.background(t,evaluate(B,t))))

    def match(self,B,x,u):
        t=V(1915)
        return Ball(t,self.w,iff(self.entry(u,t),self.patch(B,x,t)))

    def output(self,B,x):
        u=V(1916)
        return Bex(u,self.U,AND(self.match(B,x,u),self.beta(u)))

    def patched(self):
        # The number representing the patched neighbour really exists
        # and is unique. Both the free inputs and neighbour are bit codes.
        x,t,u,v,p=vs(1920,5)
        data=self.encode(self.U,self.w,self.top,self.separate,
                         lambda t:self.patch(self.B,x,t),t,u,v,p)
        return intro_all([(k,self.d) for k in self.B]+[(x,self.U)],data)

    def encode(self,U,w,top,separate,target,t,u,v,p):
        """One word below U=2^w realizing target, unique among all words."""
        j=V(7088)  # Binder of the bit agreement in Radix.separate.
        def match(y):
            i=V(1915)
            return Ball(i,w,iff(self.bits.bit(U,y,i),target(i)))
        pu,log=split(proj(top,0))
        def valid(t,p):return iff(EQ(p,W.O),target(t))
        def exists(t):return Bex(p,self.bits.rad,valid(t,p))
        g=target(t)
        def yes(hit):
            eq=refl(W.O)
            return give(exists(t),W.O,next_gt(W.O),pair(intro(eq.f,hit),intro(g,eq)))
        def no(miss):
            eq=EQ(W.Z,W.O)
            never=absurd(L(hyp(eq),pa(6)),pa(15,W.O),g)
            false=absurd(hyp(g),miss,eq)
            return give(exists(t),W.Z,self.bits.pos,pair(intro(eq,never),intro(g,false)))
        each=intro_all([(t,w)],decide(g,yes,no))
        code=self.bits.collect(U,w,pu,log,valid,each)
        def unique(u):return Ball(v,U,IF(match(v),EQ(u,v)))
        result=Bex(u,U,AND(match(u),unique(u)))
        def witness(lu,all_digits):
            t=V(1915)
            lt=hyp(LT(t,w))
            def decode(lp,piece):
                read,known=split(piece)
                val=self.bits.bit(U,u,t)
                digit=self.bits.only(U,u,t,W.O,p,next_gt(W.O),lp,hyp(val),read)
                truth=rw(hyp(EQ(p,W.O)),lambda z:self.bits.read(U,u,t,z),read)
                return together(pair(intro(val,flip(digit)),intro(EQ(p,W.O),truth)),known)
            corr=intro_all([(t,w)],get(inst(all_digits,t,lt),p,decode))
            other=hyp(match(v))
            lj=hyp(LT(j,w))
            agree=together(inst(corr,j,lj),reverse(inst(other,j,lj)))
            same=use(many(separate,(u,lu),(v,hyp(LT(v,U)))),intro_all([(j,w)],agree))
            return give(result,u,lu,pair(corr,intro_all([(v,U)],intro(other.f,same))))
        return get(code,u,witness)

    def local(self,B):
        x,y,t=vs(157,3)
        U,w=self.U,self.w
        patch=lambda x:self.patch(B,x,t)
        eq=hyp(IF(self.meet(B,t),iff(self.entry(x,t),self.entry(y,t))))
        def way(x,y,i):
            a,b=split(hyp(patch(x)))
            m=hyp(self.meet(B,t))
            hit=use(proj(use(eq,m),i),use(a,m))
            return intro(patch(x),pair(intro(m.f,hit),b))
        xy=[(x,U),(y,U)]
        local=intro_all(xy+[(t,w)],intro(eq.f,pair(way(x,y,0),way(y,x,1))))
        all_equal=hyp(Ball(t,w,iff(patch(x),patch(y))))
        u=V(1927)
        def carry(lu,data):
            match,one=split(data)
            t=V(1915)
            lt=hyp(LT(t,w))
            same=together(inst(match,t,lt),reverse(inst(all_equal,t,lt)))
            return give(self.output(B,x),u,lu,pair(intro_all([(t,w)],same),one))
        yes=hyp(self.output(B,y))
        val=intro_all(xy,intros([all_equal.f,yes.f],get(yes,u,carry)))
        return local,val

    # A position is selected from the two rows alone, before any output
    # or seed bit is examined. Use the lexicographically least cover.
    def covers(self,B,a,b):
        t=V(144)
        return Ball(t,self.w,IF(self.meet(B,t),OR(EQ(t,a),EQ(t,b))))

    def can_start(self,B,a):
        b=V(141)
        return Bex(b,self.w,self.covers(B,a,b))

    def chosen(self,B,a,b):
        u,v=V(1932),V(1935)
        fst=AND(self.can_start(B,a),Ball(u,a,-self.can_start(B,u)))
        snd=AND(self.covers(B,a,b),Ball(v,b,-self.covers(B,a,v)))
        return AND(fst,snd)

    def choose(self,B,ne):
        u,v,r,s=vs(1936,4)
        w=self.w
        covers=law(self.contact,*self.A,*B,ne)
        def pair_of(lu,lv,p):
            some_b=give(self.can_start(B,u),v,lv,p)
            fst=first(lambda x:self.can_start(B,x),w,u,some_b,lu,1930)
            a,b=V(1931),V(1934)
            goal=some([(a,w),(b,w)],self.chosen(B,a,b))
            def left(la,f):
                def witness(ls,k):
                    snd=first(lambda x:self.covers(B,r,x),w,s,k,ls,1933)
                    return get(snd,b,lambda lb,g:put(goal,[(r,la),(b,lb)],pair(f,g)))
                return get(proj(f,0),s,witness)
            return get(fst,r,left)
        return wrap_ex(covers,[u,v],pair_of)

    def coords(self,B,a,b):return [(k,self.d) for k in B]+[(a,self.w),(b,self.w)]

    def address(self,j,B,a,b):return AND(EQ(j,index(B,self.d)),self.chosen(B,a,b))

    def unique(self,j,B,a,b):
        C=vs(1940,3)
        r,s=vs(1943,2)
        return every(self.coords(C,r,s),IF(self.address(j,C,r,s),
                 conj(*[EQ(x,y) for x,y in zip([*B,a,b],[*C,r,s])])))

    def same_triple(self,B,C,limits,more,e):
        d=self.d
        def compare(e,x,y,i):
            lo,hi=add(x[1],mul(d,x[2])),add(y[1],mul(d,y[2]))
            if i==1:lo,hi=x[2],y[2]
            lhs=pa(3,mul(d,lo),x[i])
            rhs=pa(3,y[i],mul(d,hi))
            return split_digit(self.pd,lo,hi,x[i],y[i],limits[i],more[i],combine(lhs,e,rhs))
        rest,x=compare(e,B,C,0)
        z,y=compare(rest,B,C,1)
        return x,y,z

    def address_unique(self,j,B,a,b,limits,addr):
        C=vs(1940,3)
        r,s=vs(1943,2)
        hs=given([LT(k,self.d) for k in C])
        other=hyp(self.address(j,C,r,s))
        e=trans(flip(proj(addr,0)),proj(other,0))
        x,y,z=self.same_triple(B,C,limits,hs,e)
        # Compare minimal covers for exactly the same polynomial.
        alt=proj(other,1)
        for k,eq in enumerate([x,y,z]):
            alt=rw(flip(eq),lambda t:self.chosen([*B[:k],t,*C[k+1:]],r,s),alt)
        f,g=split(proj(addr,1))
        h,k=split(alt)
        l=first_unique(a,r,f,h)
        k=rw(flip(l),lambda t:AND(self.covers(B,t,s),Ball(V(1935),s,
                           -self.covers(B,t,V(1935)))),k)
        m=first_unique(b,s,g,k)
        return check(self.unique(j,B,a,b),intro_all(self.coords(C,r,s),
                    intro(other.f,pack(x,y,z,l,m))))

    def answer(self,B,a,b,code):
        x=V(157)
        u,v=vs(165,4),vs(169,4)
        def box(ds):return [(i,twice(W.O)) for i in ds]
        real=some(box(u),EQ(code,binary(u)))
        l,h=self.entry(x,a),self.entry(x,b)
        def correct(i):
            pattern=AND(l if i&1 else -l,h if i&2 else -h)
            return Ball(x,self.U,IF(pattern,iff(EQ(v[i],W.O),self.output(B,x))))
        return AND(real,every(box(v),IF(EQ(code,binary(v)),conj(*(correct(i) for i in range(4))))))

    def offrow(self,j):return -EQ(index(self.A,self.d),j)

    def valid(self,j,c):
        B=self.B
        a,b=vs(1946,2)
        data=conj(self.address(j,B,a,b),self.unique(j,B,a,b),self.answer(B,a,b,c))
        return IF(self.offrow(j),some(self.coords(B,a,b),data))

    def supply(self):
        j,a,b,c,v=vs(1948,5)
        B=self.B
        lj=hyp(LT(j,self.h))
        entry=Bex(v,self.words.rad,self.valid(j,v))
        def self_row(is_self):
            clause=self.valid(j,W.Z)
            q=absurd(hyp(self.offrow(j)),is_self,W.expr[clause][2])
            return give(entry,W.Z,self.words.pos,intro(self.offrow(j),q))
        def different(ne):
            triple=law(self.rows,j,lt_le(lj,self.height))
            def read_triple(lx,ly,lz,eq):
                limits=[lx,ly,lz]
                diff=rw(eq,lambda i:self.offrow(i),ne)
                def positions(la,lb,chosen):
                    addr=pair(eq,chosen)
                    un=self.address_unique(j,B,a,b,limits,addr)
                    raw=table(self.U,self.w,a,b,self.entry,lambda x:self.output(B,x),
                              lambda t:self.meet(B,t),*self.local(B),parts(chosen,[1,0]))
                    def finish_digit(lc,ans):
                        schema=self.valid(j,c)
                        detail=put(W.expr[schema][2],list(zip([*B,a,b],[*limits,la,lb])),
                                   pack(addr,un,ans))
                        return give(entry,c,lc,intro(ne.f,detail))
                    return get(raw,c,finish_digit)
                return wrap_ex(self.choose(B,diff),[a,b],positions)
            return wrap_ex(triple,B,read_triple)
        return intro_all([(j,self.h)],decide(self.offrow(j),different,self_row))

    def archive(self):
        entries=self.supply()
        digits=self.words.collect(self.X,self.h,self.pX,self.log,self.valid,entries)
        c,j,v,r=vs(1953,4)
        X,h,rad=self.X,self.h,self.words.rad
        def read(c,j,v):return self.words.read(X,c,j,v)
        def slot(c,j):
            unique=Ball(r,rad,IF(read(c,j,r),EQ(v,r)))
            return Bex(v,rad,conj(read(c,j,v),unique,self.valid(j,v)))
        goal=Bex(c,self.words.cap(X),Ball(j,h,slot(c,j)))
        def got(lc,each):
            lj=hyp(LT(j,h))
            def use_digit(lv,data):
                rd,valid=split(data)
                alt=hyp(read(c,j,r))
                same=self.words.only(X,c,j,v,r,lv,hyp(LT(r,rad)),rd,alt)
                un=intro_all([(r,rad)],intro(alt.f,same))
                return give(slot(c,j),v,lv,pack(rd,un,valid))
            clear=get(inst(each,j,lj),v,use_digit)
            return give(goal,c,lc,intro_all([(j,h)],clear))
        return get(digits,c,got)

    def signal(self,x,a,b,ds):
        lo,hi=self.entry(x,a),self.entry(x,b)
        return [conj(lo if i&1 else -lo,hi if i&2 else -hi,EQ(k,W.O))
                for i,k in enumerate(ds)]

    def lookup(self,c,j,x):
        # This test is intentionally a formula of plain arithmetic.
        B=vs(1960,3)
        a,b,v=vs(1963,3)
        ds=vs(1966,4)
        args=self.coords(B,a,b)+[(v,self.words.rad)]+[(k,twice(W.O)) for k in ds]
        z=self.signal(x,a,b,ds)
        positive=OR(z[0],OR(z[1],OR(z[2],z[3])))
        return some(args,conj(self.address(j,B,a,b),self.words.read(self.X,c,j,v),
                              EQ(v,binary(ds)),positive))

    def direct(self,j,x):
        B=vs(1970,3)
        return some([(t,self.d) for t in B],AND(EQ(j,index(B,self.d)),self.output(B,x)))

    def evaluate(self,c,j,v,lv,read,only,valid,different):
        B=self.B
        a,b=vs(1946,2)
        x=V(1973)
        lx=hyp(LT(x,self.U))
        L=self.lookup(c,j,x)
        O=self.direct(j,x)
        def describe(l0,l1,l2,la,lb,facts):
            limits=[l0,l1,l2]
            addr,unique,answer=split(facts,3)
            actual,exact=split(answer)
            positions=list(zip([*B,a,b],[*limits,la,lb]))

            # Any successful decoding used the unique addresses and digit.
            C=vs(1960,3)
            r,s,g=vs(1963,3)
            ds=vs(1966,4)
            def witness(*args):
                bounds=args[:5]
                lg,*bits=args[5:-1]
                alt,located,decomp,yes=split(args[-1],4)
                same=use(many(unique,*zip([*C,r,s],bounds)),alt)
                *_,first,second=split(same,5)
                eq=use(inst(only,g,lg),located)
                cases4=split(use(many(exact,*zip(ds,bits)),trans(eq,decomp)),4)
                def hit(i,h):
                    low,high,positive=split(h,3)
                    f=rw(flip(first),lambda z:self.entry(x,z) if i&1 else -self.entry(x,z),low)
                    k=rw(flip(second),lambda z:self.entry(x,z) if i&2 else -self.entry(x,z),high)
                    match=use(inst(cases4[i],x,lx),pair(f,k))
                    return use(proj(match,0),positive)
                def any_hit(i,h):
                    if i==3:return hit(3,h)
                    _,p,q=W.expr[h.f]
                    return cases(h,hit(i,hyp(p)),any_hit(i+1,hyp(q)))
                out=any_hit(0,yes)
                return put(O,positions[:3],pair(proj(addr,0),out))
            forward=intro(L,wrap_ex(hyp(L),[*C,r,s,g,*ds],witness))

            # A direct success survives substituting the coded truth table.
            T=vs(1970,3)
            def source(lt0,lt1,lt2,data):
                e,flag=split(data)
                equality=trans(flip(proj(addr,0)),e)
                eqs=self.same_triple(B,T,limits,[lt0,lt1,lt2],equality)
                for k,eq in enumerate(eqs):
                    flag=rw(flip(eq),lambda u:self.output([*B[:k],u,*T[k+1:]],x),flag)
                def digits(*args):
                    ls=args[:-1]
                    num=args[-1]
                    tests=split(use(many(exact,*zip(ds,ls)),num),4)
                    signals=self.signal(x,a,b,ds)
                    def certify(i,p,q):
                        test=use(inst(tests[i],x,lx),pair(p,q))
                        success=pack(p,q,use(proj(test,1),flag))
                        formula=signals[3]
                        for t in [2,1,0]:
                            if t==i:success=ors(success,formula)
                            elif t<i:success=ors(success,signals[t],False)
                            formula=OR(signals[t],formula)
                        return check(formula,success)
                    def high(i,p):
                        return decide(self.entry(x,b),lambda q:certify(i+2,p,q),lambda q:certify(i,p,q))
                    yes=decide(self.entry(x,a),lambda p:high(1,p),lambda p:high(0,p))
                    values=positions+[(v,lv)]+list(zip(ds,ls))
                    return put(L,values,pack(addr,read,num,yes))
                return wrap_ex(actual,ds,digits)
            backward=intro(O,wrap_ex(hyp(O),T,source))
            return intro_all([(x,self.U)],pair(forward,backward))
        return wrap_ex(use(valid,different),[*B,a,b],describe)

    def packed(self):
        c,j,v=vs(1953,3)
        x=V(1973)
        formula=Ball(x,self.U,iff(self.lookup(c,j,x),self.direct(j,x)))
        goal=Bex(c,self.words.cap(self.X),Ball(j,self.h,IF(self.offrow(j),formula)))
        def got(lc,each):
            lj,ne=given([LT(j,self.h),self.offrow(j)])
            def row(lv,data):
                return self.evaluate(c,j,v,lv,*split(data,3),ne)
            table=get(inst(each,j,lj),v,row)
            result=intro_all([(j,self.h)],intro(ne.f,table))
            return give(goal,c,lc,result)
        return get(self.archive(),c,got)

    def build(self):
        result=self.packed()
        return close([self.X,self.h,self.U,self.w,self.d,*self.A],
                     [self.pX,self.log,self.top,self.pw,self.pd,self.height],pair(self.real,result))


def prove():
    setup(sys.argv[2])
    W.subst_lemma=cache(W.subst_lemma)
    P.init()
    design=specialize.copy('design',R,directory=Path(sys.argv[3]))
    obj=Neighbours(sys.argv[1],design)
    finish(obj.build())


if __name__=='__main__':prove()

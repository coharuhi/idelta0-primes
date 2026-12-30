"""Count primary-divisor slots in a single polynomial row using primitive counters."""
from binary_field import names as polynomial_names,upper,product_code,irreducible
from book import Book,first_unique
from dyadic import Powers,dy
from edit_places import EditPlaces,Growth
from reading import move_index
from reward import difference
from applied import Applied
from short import *


def leading(x,k):return conj(dy(k),LE(k,x),LT(x,twice(k)))


@cache
def divides(f,g):
    v=V(3969)
    return Bex(v,upper(g),product_code(f,v,g))


@cache
def primary(f,p):
    u=V(2892)
    return conj(irreducible(p),LT(W.O,f),Ball(u,suc(f),chain(LT(W.O,u),divides(u,f),divides(p,u))))


def label(f,i):
    p=V(2930)
    return Bex(p,suc(f),conj(primary(f,p),dy(i),LE(twice(i),p)))


def slot(m,f,i):return add(mul(m,f),i)


@cache
def mark(m,g,j):
    f,i=vs(2931,2)
    return some([(f,twice(m)),(i,m)],conj(EQ(j,slot(m,f,i)),label(f,i),divides(f,g)))


class Incidence:
    def __init__(self,C,b,v,two,top):
        self.C,self.b,self.v,self.two,self.top=C,b,v,two,top
        m=self.m=sq(sq(C.H))
        self.pm=C.high[2]
        self.width=twice(sq(m))
        self.lw=C.adj(D.times_r(two,C.high[3]),self.width,C.below())
        self.lm=C.adj(D.factor(C.high[3],m),m,C.below())
        self.g=Growth(b)
        self.places=EditPlaces(self.g)
        self.power=Powers(b).least()
        self.dm=law(self.power,v,m,top)

    def arithmetic(self):
        def ren(i):return polynomial_names.get(i,i)
        proof=specialize.copy('primary_facts',lambda x,y:W.syntax('R',x,y),ren,directory=self.C.kit)
        (self.empty,self.remove,self.column,self.products,self.same_primary,
         self.small_prime,self.quotient,self.leading)=split(proof,8)
        self.bands,self.unique,self.cancel=split(self.products,3)
        stats('primary-divisor arithmetic')

    def count_places(self):
        b,m,M=self.b,self.m,self.M
        k,x,u,t,j,z=vs(4100,6)
        def formula(k):
            return Ball(x,suc(m),IF(b.place(k,x),schema([M.given(x,z)],EQ(z,k))))
        pl=hyp(b.place(W.Z,x))
        same=first_unique(x,W.O,pl,self.g.unit)
        A=M.given(x,z)
        none=prove_by_contra(dy(W.Z),proj(hyp(dy(W.Z)),0),pa(15,W.Z))
        def zero(B):
            one=move_index(M,same,A)
            index=move_index(M,flip(eq0(W.O)),one)
            start=M.step(W.Z,self.pm,index,B,self.mask.value(W.Z,none))
            return combine(start,pa(1,B[0]),M.zero(B))
        head=read([(M,W.Z,V(4106))],zero)
        base=intro_all([(x,suc(m))],intro(pl.f,claim([A],head)))
        now,lx=given([b.place(suc(k),x),LT(x,suc(m))])
        def previous(lu,data):
            low,same=split(data)
            pu=parts(low,[0,0])
            cap=left(same,D.from_succ(x,m,lx))
            prior=use(inst(hyp(formula(k)),u,lt_trans(lu,lx)),low)
            def first(xs):
                return intro(LT(u,W.Z),absurd(hyp(LT(u,W.Z)),pa(5,u),EQ(xs[0][0],suc(k))))
            def tick(lt,prev,old,new):
                ge=D.from_succ(u,t,hyp(LT(u,suc(t))))
                def after(gt):
                    here=use(prev,gt)
                    def no(_,place):
                        def small(le):
                            bad=self.g.monotone(j,k,t,u,place,low,le)
                            return absurd(gt,bad,-dy(t))
                        def big(l):
                            bound=self.g.monotone(suc(k),j,twice(u),t,law(self.g.step,k,u,low),place,D.discard(k,j,l))
                            return absurd(lt,bound,-dy(t))
                        return decide(LE(j,k),small,big)
                    miss=get(law(self.places.exponents,t,hyp(dy(t))),j,no)
                    # Turn the contradiction under dy(t) into the negative literal.
                    miss=prove_by_contra(dy(t),hyp(dy(t)),miss)
                    step=M.step(t,lt_le(lt,cap),new[0],old[0],self.mask.value(t,miss))
                    return combine(step,pa(1,old[0][0]),here)
                def point(e):
                    anchor=take(prior,move_index(M,flip(e),old[0]))
                    bit=rw(e,dy,law(self.power,k,u,low))
                    step=M.step(t,lt_le(lt,cap),new[0],old[0],self.mask.value(t,bit))
                    return trans(step,lift(anchor,suc))
                return intro(LT(u,suc(t)),with_le(ge,after,point))
            run=induct(twice(u),t,4110,lambda t:[(M,t)],
                lambda t,z:IF(LT(u,t),EQ(z,suc(k))),first,tick)
            final=take(run,move_index(M,same,A))
            return use(final,add_pos_left(u,pu))
        inc=claim([A],get(law(b.prev,k,x,now),u,previous))
        step=intro_all([(x,suc(m))],intro(now.f,inc))
        return induction(k,formula(k),base,step)

    def masks(self):
        self.mask=Indicator(self.C,dy)
        self.M=Prefix(self.C.sum('dyadic places',[],self.lm,self.mask),self.C.B)
        self.counted=self.count_places()
        stats('the count below a binary place is its exponent')


    def row_bit(self,g):return Indicator(self.C,lambda j:mark(self.m,g,j))

    def difference(self,g,h,c,e,em,fits,changed):
        """Compare two rows before, inside and after the translated block."""
        C,M=self.C,self.M
        A,B=self.row(g),self.row(h)
        a,b=self.row_bit(g),self.row_bit(h)
        x,y,z=vs(4120,3)
        def values(j,l):return [A.given(j,x),B.given(j,y),M.given(l,z)]
        def initial():
            xs=values(W.Z,W.Z)
            return claim(xs,combine(A.zero(xs[0]),C.norm(W.Z,add(W.Z,W.Z)),
                lift(flip(B.zero(xs[1])),lambda v:add(v,W.Z)),
                lift(flip(M.zero(xs[2])),lambda v:add(y,v))))
        def phase(begin,n,end,bound,stage,before):
            active=stage==1
            t,r=vs(4127,2)
            def pos(i):return add(begin,i)
            def index(i):return i if active else (W.Z if stage==0 else e)
            def cols(i):return [(A,pos(i)),(B,pos(i)),(M,index(i))]
            def first(xs):
                l=pa(1,begin)
                return take(before,move_index(A,l,xs[0]),move_index(B,l,xs[1]),xs[2])
            def tick(lt,prev,old,now):
                j=pos(t)
                lj=lt_le(D.add_l(begin,lt),bound)
                keep,delta=split(inst(changed,j,lj))
                gain,loss=split(delta)
                placed=W.expr[gain.f][2]
                shift=C.norm(pos(suc(t)),suc(j))
                def done(p,q,bit0=None):
                    ax=A.step(j,lj,move_index(A,shift,now[0]),old[0],a.value(j,p))
                    by=B.step(j,lj,move_index(B,shift,now[1]),old[1],b.value(j,q))
                    if active:
                        mz=M.step(t,lt_le(lt,em),now[2],old[2],self.mask.value(t,bit0))
                    else:mz=M.same(index(t),now[2],old[2])
                    mid=lift(prev,lambda v:add(v,W.O if p.f==a.pred(j) else W.Z))
                    y0,z0=D.data(by)[1],D.data(mz)[1]
                    return combine(ax,mid,C.norm(D.data(mid)[1],add(y0,z0)),
                        lift(flip(by),lambda v:add(v,z0)),lift(flip(mz),lambda v:add(y,v)))
                def new(hit):
                    p,q=split(use(loss,hit))
                    def got(lr,data):
                        index_eq,di,small=split(data,3)
                        if stage==0:
                            early=L(flip(eq0(t)),lt)
                            return absurd(early,right(flip(index_eq),D.in_sum(c,r)),EQ(x,add(y,z)))
                        if stage==2:
                            return absurd(L(flip(index_eq),D.add_l(c,small)),
                                          D.in_sum(add(c,e),t),EQ(x,add(y,z)))
                        same=cancel_left(index_eq,t,r)
                        return done(p,q,rw(flip(same),dy,di))
                    return get(hit,r,got)
                def no(miss):
                    bit0=None
                    if active:
                        here=give(placed,t,lt_le(lt,em),pack(refl(j),hyp(dy(t)),lt))
                        bit0=prove_by_contra(dy(t),here,miss)
                    def yes(q):return done(use(keep,q),q,bit0)
                    def neither(q):
                        bad=use(gain,pair(hyp(a.pred(j)),q))
                        return done(prove_by_contra(a.pred(j),bad,miss),q,bit0)
                    return decide(b.pred(j),yes,neither)
                return decide(placed,new,no)
            proof=induct(n,t,4120,cols,lambda _,x,y,z:EQ(x,add(y,z)),first,tick)
            xs=values(D.data(end)[1],index(n))
            return claim(xs,take(proof,move_index(A,flip(end),xs[0]),move_index(B,flip(end),xs[1]),xs[2]))
        cw=le_le(D.in_sum(c,self.m),fits)
        ce=le_le(D.plus_l(c,em),fits)
        first=phase(W.Z,c,eq0(c),left(flip(eq0(c)),cw),0,initial())
        second=phase(c,e,refl(add(c,e)),ce,1,first)
        return difference(ce,V(4130),lambda n,eq:phase(add(c,e),n,eq,same_le(eq),2,second))

    def degrees(self):
        C,b,W0=self.C,self.b,self.width
        n,g,k,x,j,h,u,e,c,y,z,v=vs(4131,12)
        m=self.m
        def body(g):
            return Ball(k,suc(m),chain(LT(W.Z,g),LT(g,twice(m)),leading(g,k),
                schema([self.row(g).given(W0,x)],b.place(x,k))))
        def inv(n):return Ball(g,n,body(g))
        base=intro_all([(g,W.Z)],absurd(hyp(LT(g,W.Z)),pa(5,g),body(g)))
        old=hyp(inv(n))
        row=self.row(n)
        value=row.given(W0,x)
        lk,pn,ln,top=given([LT(k,suc(m)),LT(W.Z,n),LT(n,twice(m)),leading(n,k)])
        def unit(eq):
            def start(xs):return row.zero(xs[0])
            def tick(lt,prev,a,d):
                miss=rw(eq,lambda t:-mark(m,t,j),at(self.empty,m,j))
                step=row.step(j,lt,d[0],a[0],self.row_bit(n).value(j,miss))
                return combine(step,pa(1,a[0][0]),prev)
            proof=induct(W0,j,4144,lambda t:[(row,t)],lambda _,v:EQ(v,W.Z),start,tick)
            zero=take(proof,value)
            one=D.anti(one_le(parts(top,[0,0])),right(flip(eq),split(top,3)[1]))
            fixed=rw(one,lambda t:b.place(W.Z,t),self.g.unit)
            return rw(flip(zero),lambda t:b.place(t,k),fixed)
        def split_row(large):
            def found(lh,lu,le,lc,data):
                low,de,match,fit,delta=split(data,5)
                em=D.from_succ(e,m,le)
                diff=self.difference(n,h,c,e,em,fit,delta)
                positive=lt_le(parts(low,[0,0]),split(low,3)[1])
                earlier=law(old,h,lh,u,lu,positive,lt_trans(lh,ln),low)
                def exponent(_,where):
                    positions=use(inst(at(self.counted,v),e,le),proj(where,1))
                    def combine_rows(B,D0):
                        small=take(earlier,B)
                        exact=take(positions,D0)
                        pl=rw(flip(exact),lambda t:b.place(t,e),proj(where,1))
                        whole=law(self.g.product,z,e,pl,y,u,small)
                        loc=rw(flip(match),lambda t:b.place(add(z,y),t),whole)
                        count=trans(take(diff,value,B,D0),pa(3,y,z))
                        return rw(flip(count),lambda t:b.place(t,k),loc)
                    return read([(self.row(h),W0,y),(self.M,e,z)],combine_rows)
                return get(law(self.places.lemma(),self.v,m,e,self.top,em,de),v,exponent)
            return wrap_ex(law(self.remove,m,n,k,self.dm,large,ln,top),[h,u,e,c],found)
        result=with_le(one_le(pn),split_row,unit)
        last=intro_all([(k,suc(m))],intros([pn.f,ln.f,top.f],claim([value],result)))
        lg=hyp(LT(g,suc(n)))
        now=with_le(D.from_succ(g,n,lg),lambda l:inst(old,g,l),lambda e:rw(flip(e),body,last))
        proof=induction(n,inv(n),base,intro_all([(g,suc(n))],now))
        r=V(4147)
        return gen(r,inst(at(proof,suc(r)),r,next_gt(r)))

    def rows(self):
        self.arithmetic()
        self.masks()
        g=V(4146)
        self.row_laws=self.C.sum('primary-divisor row',[g],self.lw,self.row_bit(g))
        self.row=self.C.family(self.row_laws)
        self.degree=self.degrees()
        stats('row count equals polynomial degree')


def demo(C):
    b=Book(C.kit/'capacity.lk')
    v=V(4180)
    m=sq(sq(C.H))
    two,top=given([LE(twice(W.O),m),b.place(v,m)])
    t=Incidence(C,b,v,two,top)
    t.rows()
    return close([v],[two,top],pair(t.row_laws,t.degree))


if __name__=='__main__':export(demo,*sys.argv[1:],sums=Applied)

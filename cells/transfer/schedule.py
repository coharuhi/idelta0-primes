"""One prescribed reading for each earlier stage of a word."""
from fibers import Fibers
from products import Products
from colours import Palette
from located import *
from survivors import interval,small
from slots import only_first
from occupied_cells import Applied,Bits
from xor_shift import dy


class Schedule:
    def __init__(self,C,s,N,Q,J,base,palette,f,pitch):
        self.C,self.s,self.N,self.Q,self.J=C,s,N,Q,J
        self.base,self.palette,self.f=base,palette,f
        self.q,self.r,self.p=f.q,f.r,f.p
        self.S,self.pitch=mul(sq(self.p),self.q),pitch
        self.top=hyp(s.b.place(pitch,self.S))
        self.top_cell=hyp(self.scale(J,Q))
        self.above=hyp(LT(W.O,Q))

    def scale(self,i,t):return self.s.b.place(mul(i,self.r),t)

    def at(self,j,v):return add(mul(j,self.pitch),v)

    def word(self,j,y,a):
        v=V(2709)
        bit=self.s.bits.bit
        return Ball(v,self.pitch,iff(bit(self.S,a,v),bit(self.s.X,y,self.at(j,v))))

    def section(self,t):return Fibers(self.C,self.N,t,self.palette,self.f)

    def prescribed(self,j,t,y,h):
        a=V(2710)
        return Bex(a,self.S,AND(self.word(j,y,a),self.section(t).reading(h,a)))

    def kept(self,y,h,limit):
        j,t=vs(2711,2)
        return every([(j,self.J),(t,limit)],IF(self.scale(j,t),self.prescribed(j,t,y,h)))

    def unit(self,y,h):
        j,t=vs(2711,2)
        scale=hyp(self.scale(j,t))
        clash=lt_le(hyp(LT(t,W.O)),one_le(parts(scale,[0,0])))
        none=absurd(clash,pa(15,t),self.prescribed(j,t,y,h))
        return intro_all([(j,self.J),(t,W.O)],intro(scale.f,none))

    def positive(self):
        r=self.r
        zero=hyp(LE(r,W.Z))
        eq=D.anti(zero,pa(5,r))
        power=trans(lift(eq,lambda z:mul(self.J,z)),pa(9,self.J))
        unit=rw(flip(power),lambda n:self.s.b.hit(n,W.O),pair(pa(6),self.s.b.unit))
        return prove_by_contra(zero.f,unit,inst(proj(self.top_cell,1),W.O,self.above))

    def increasing(self):
        # The logarithm indices are numbers of digits. The compared
        # places are supplied, so no unbounded power function is used.
        i,j,t,T=vs(2713,4)
        lt,low,high=given([LT(i,j),self.scale(i,t),self.scale(j,T)])
        proper=D.mul_lt(lt,self.positive())
        places=Places(self.s.b,T,mul(j,self.r),high)
        v=V(2717)
        def smaller(lv,record):
            eq=first_unique(v,t,proj(record,0),low)
            return L(eq,lv)
        result=get(inst(places.factors(),mul(i,self.r),proper),v,smaller)
        return close([i,j,t,T],[lt,low,high],result)

    def earlier(self,i,j,t,T,low,high,less):
        other=hyp(LE(j,i))
        def before(lt):
            large=law(self.grows,j,i,T,t,lt,high,low)
            return weak_lt(large)
        def same(eq):
            aligned=rw(eq,lambda z:self.scale(z,T),high)
            return same_le(first_unique(T,t,aligned,low))
        return prove_by_contra(other.f,less,with_le(other,before,same))

    def fixed(self):
        j,y,a,b=vs(2718,4)
        la,lb,one,two=given([LT(a,self.S),LT(b,self.S),self.word(j,y,a),self.word(j,y,b)])
        i=V(7088)
        li=hyp(LT(i,self.pitch))
        agree=together(inst(one,i,li),reverse(inst(two,i,li)))
        sep=self.s.bits.separate(self.S,self.pitch,self.top)
        same=use(many(sep,(a,la),(b,lb)),intro_all([(i,self.pitch)],agree))
        return close([j,y,a,b],[la,lb,one,two],same)

    def initialize(self,bits):
        self.grows=self.increasing()
        self.single=self.fixed()
        self.perm=self.f.permutation() if hasattr(self.f,'sep') else self.make_permutation()
        bits.use_binary()
        self.powers=PlaceProducts(self.s.b)
        self.levels=self.powers.levels(self.J,self.Q,self.r,self.q,self.top_cell,self.f.top_q)

    def make_permutation(self):
        self.f.sep=self.s.bits.separate(self.q,self.r,self.f.top_q)
        return self.f.permutation()


    def refine(self):
        # A common reading within one parent interval forces the same
        # child interval. No totality or polynomial assumption is needed.
        t,h,k,T,c,s=vs(2722,6)
        g=self.section(t)
        x,u,d,a,e=vs(2728,5)
        pt,grow,one,two,first,second=given([LT(W.Z,t),EQ(T,mul(self.q,t)),
                      g.reading(h,s),g.reading(k,s),interval(h,T,c),interval(k,T,c)])
        M=V(2733)
        goal=Bex(M,suc(h),AND(interval(h,t,M),interval(k,t,M)))
        pT=H(flip(grow),product(g.pq,pt))
        def locate(h,a,e,le,z,r,lr,body,inside):
            eq,paint=split(body)
            v=add(mul(t,e),r)
            up=D.under(t,v,pt,e,r,lr,refl(v))[1]
            cap=D.times_l(pt,D.discard(e,self.q,le))
            lt=H(trans(pa(12,t,self.q),flip(grow)),lt_le(up,cap))
            raw=add(mul(t,add(mul(self.q,z),e)),r)
            row=combine(eq,self.s.b.norm(raw,add(mul(mul(self.q,t),z),v)),
                        lift(flip(grow),lambda n:add(mul(n,z),v)))
            same=D.compare(pT,z,c,*D.under(T,h,pT,z,v,lt,row),*split(inside))
            color=rw(same,lambda n:self.palette.paint(x,n,a),paint)
            cut0=rw(same,lambda n:g.cut(h,n,e,r),eq)
            child=pair(*D.under(t,h,pt,add(mul(self.q,c),e),r,lr,cut0))
            return color,child
        def start(lx,lu,ld,la,le,row):
            eq,ev,read0=split(row,3)
            other=rw(eq,lambda n:g.reading(k,n),two)
            def aligned(b,lb,f,lf,ev1,read1):
                z,r,w,v=vs(2739,4)
                def left0(_,lr,record):
                    color,I=locate(h,a,e,le,z,r,lr,record,first)
                    def right0(_,lv,data):
                        paint,J=locate(k,b,f,lf,w,v,lv,data,second)
                        match=only_first(a,b,color,paint)
                        read=rw(flip(match),lambda n:g.f.read(n,f,u,d),read1)
                        perm=law(self.perm,a,u,e,le,f,lf,d,ld,d,ld,read0,read)
                        equal=use(proj(perm,1),refl(d))
                        def index(z):return add(mul(self.q,c),z)
                        same=rw(flip(equal),lambda n:interval(k,t,index(n)),J)
                        return give(goal,index(e),small(h,t,index(e),pt,I),pair(I,same))
                    return wrap_ex(ev1,[w,v],right0)
                return wrap_ex(ev,[z,r],left0)
            return g.recover(k,x,u,d,lu,ld,other,vs(2734,5),aligned)
        return close([t,h,k,T,c,s],[pt,grow,one,two,first,second],wrap_ex(one,[x,u,d,a,e],start))

    def apart(self):
        refiner=self.refine()
        j,L0,y,h,k,c=vs(2743,6)
        lj,power,dyadic,one,two=given([LE(j,self.J),self.scale(j,L0),dy(L0),
                                         self.kept(y,h,L0),self.kept(y,k,L0)])
        i,T=vs(2749,2)
        def common(T):
            return Ball(c,suc(h),chain(interval(h,T,c),interval(k,T,c),EQ(h,k)))
        def body(i):
            return IF(LE(i,j),Ball(T,suc(L0),IF(self.scale(i,T),common(T))))
        top,first,second=given([LT(T,suc(L0)),interval(h,T,c),interval(k,T,c)])
        def row(i,proof):
            rule=intro_all([(c,suc(h))],intros([first.f,second.f],proof))
            level=intro_all([(T,suc(L0))],intro(self.scale(i,T),rule))
            return intro(LE(i,j),level)
        zero=hyp(self.scale(W.Z,T))
        hit=rw(flip(mul0(self.r)),lambda n:self.s.b.hit(n,W.O),pair(pa(6),self.s.b.unit))
        def large(l):return absurd(hit,inst(proj(zero,1),W.O,l),EQ(W.O,T))
        eq=with_le(one_le(parts(zero,[0,0])),large,lambda e:e)
        def identify(h,p):
            low,up=split(rw(flip(eq),lambda v:interval(h,v,c),p))
            return D.anti(D.from_succ(h,c,H(eq1(suc(c)),up)),left(eq1(c),low))
        start=row(W.Z,trans(identify(h,first),flip(identify(k,second))))
        before,next0=given([LE(suc(i),j),self.scale(suc(i),T)])
        limit=lt_le(next_gt(i),before)
        li=lt_le(limit,lj)
        m,t,T0,U,a,b,n=vs(2751,7)
        def level(lm,lt,lT,lU,record):
            _,low,high,_,grow,_=split(record,6)
            grow0=trans(first_unique(T,T0,next0,high),grow)
            less=law(self.grows,i,suc(i),t,T,next_gt(i),low,next0)
            room=lt_le(less,D.from_succ(T,L0,top))
            def read(kept):return use(many(kept,(i,li),(t,room)),low)
            def left0(la,record0):
                wa,hit=split(record0)
                def right0(lb,record1):
                    wb,also=split(record1)
                    same=law(self.single,i,y,a,b,la,lb,wa,wb)
                    moved=rw(flip(same),lambda s:self.section(t).reading(k,s),also)
                    found=law(refiner,t,h,k,T,c,a,parts(low,[0,0]),grow0,hit,moved,first,second)
                    previous=use(hyp(body(i)),weak_lt(limit))
                    only=use(inst(previous,t,lt_trans(room,next_gt(L0))),low)
                    return get(found,n,lambda ln,p:apply(inst(only,n,ln),*split(p)))
                return get(read(two),b,right0)
            return get(read(one),a,left0)
        step=row(suc(i),wrap_ex(inst(self.levels,i,li),[m,t,T0,U],level))
        proof=induction(i,body(i),start,step)
        end=use(inst(use(at(proof,j),pa(15,j)),L0,next_gt(L0)),power)
        first,second=given([interval(h,L0,c),interval(k,L0,c)])
        same=apply(inst(end,c,small(h,L0,c,proj(dyadic,0),first)),first,second)
        result=close([y,h,k,c],[dyadic,one,two,first,second],same)
        return close([j,L0],[lj,power],result)

    def separate(self,bits,limit=None):
        if limit is None:
            return law(self.apart_rule,self.J,self.Q,pa(15,self.J),self.top_cell)
        j=V(4905)
        return law(self.apart_rule,j,limit,weak_lt(hyp(LT(j,self.J))),hyp(self.scale(j,limit)))


def example(C,window=False):
    s=Stored(C.kit)
    N,J,r,q,k,B,field,addr,Q,pitch=vs(2603,8)+vs(2672,2)
    if window:r,pitch=V(7470),V(7430)
    fq=hyp(s.b.place(r,q))
    f=Products(s,sq(sq(C.H)),q,r,B,k,field,fq,None)
    a=Schedule(C,s,N,Q,J,None,Palette(C,N,addr),f,pitch)
    a.initialize(Bits(C))
    return a,[N,J,r,q,field,addr,Q,pitch],[fq,a.top,a.top_cell,a.above]


def prove(C):
    a,args,gs=example(C)
    return close(args,gs,a.apart())


if __name__=='__main__':export(prove,*sys.argv[1:],sums=Applied)

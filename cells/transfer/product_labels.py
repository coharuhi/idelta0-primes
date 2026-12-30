"""Count regular coincidences using their field point and product label."""
from labels import Labels
from register import Register
from triple import split_digit
from short import *


class ProductRows(Register):
    def reading(self,h,s):return self.shear.reading(h,s)


class ProductLabels(Labels):
    def __init__(self,R,N):
        self.R,self.C,self.N=R,R.C,N
        self.f=R.shear
        self.B,self.p,self.q=self.f.B,self.f.p,self.f.q
        self.factor=hyp(EQ(mul(self.B,self.p),N))
        self.positive=parts(self.f.f.top_B,[0,0])

    def prepare(self):
        i,j,a=vs(2677,3)
        laws=self.C.sum('high-bit labels of regular coincidences',[i,j,a],pa(15,self.C.below()),
                        self.indicator((i,j),a))
        rows=self.C.family(laws)
        self.occ=lambda off,n:rows(*off,n)

    def label(self,x,v):return add(mul(self.B,x),v)

    def mark(self,i,j,s,z):
        x,u,d,v,h,k=vs(2680,6)
        slots=[(x,self.p),(u,self.p),(d,self.q),(v,self.B),(h,self.R.N),(k,self.R.N)]
        data=conj(EQ(s,self.f.index(x,u,d)),EQ(z,self.label(x,v)),
                  self.R.image(i,h),self.R.image(j,k),
                  self.f.collision(h,k,x,u,d),self.f.label(h,k,x,u,v))
        return some(slots,data)

    def used(self,off,n,z):
        s=V(2686)
        return Bex(s,n,self.mark(*off,s,z))

    def fresh(self,i,j,s):
        z=V(2687)
        return Bex(z,self.N,AND(self.mark(i,j,s,z),-self.used((i,j),s,z)))

    def smaller(self,x,v,lx,lv):
        lower=D.add_l(mul(self.B,x),lv)
        le=D.times_l(self.positive,D.discard(x,self.p,lx))
        top=self.C.adj(le,add(mul(self.B,x),self.B),mul(self.B,self.p))
        return H(self.factor,lt_le(lower,top))

    def make_fresh(self,A,B,fn,x,u,d,lx,lu,ld,collision,valid):
        R=self.R
        i,li,h,lh=A[0],A[1],A[6],A[7]
        j,lj,k,lk=B[0],B[1],B[6],B[7]
        s=self.f.index(x,u,d)
        v,r,X,U,D0,V0,H0,K0=vs(2688,8)
        def marked(lv,data):
            label,only=split(data)
            z=self.label(x,v)
            slots=[(x,lx),(u,lu),(d,ld),(v,lv),(h,lh),(k,lk)]
            item=pack(refl(s),refl(z),R.represented(A),R.represented(B),collision,label)
            hit=put(self.mark(i,j,s,z),slots,item)
            old=hyp(self.used((i,j),s,z))
            def earlier(lr,record):
                def chosen(lX,lU,lD,lV,lH,lK,body):
                    index,code,h0,k0,both,tag=split(body,6)
                    same_x,same_v=split_digit(self.positive,x,X,v,V0,lv,lV,code)
                    same_h=apply(many(fn,(i,li),(H0,lH),(h,lh)),h0,R.represented(A))
                    same_k=apply(many(fn,(j,lj),(K0,lK),(k,lk)),k0,R.represented(B))
                    def view(a,b,c,e):
                        return AND(self.f.collision(a,b,c,U,D0),self.f.label(a,b,c,U,e))
                    step=rw(same_h,lambda a:view(a,K0,X,V0),pair(both,tag))
                    step=rw(same_k,lambda b:view(h,b,X,V0),step)
                    step=rw(flip(same_x),lambda c:view(h,k,c,V0),step)
                    moved=rw(flip(same_v),lambda e:view(h,k,x,e),step)
                    same_u=apply(many(only,(U,lU),(D0,lD)),*split(moved))
                    raw=proj(proj(moved,0),0)
                    known=rw(flip(same_u),lambda a:self.f.reading(h,self.f.index(x,a,D0)),raw)
                    same_d=law(self.f.single,h,x,u,D0,d,lu,lD,ld,known,proj(collision,0))
                    e=combine(index,lift(flip(same_x),lambda c:self.f.index(c,U,D0)),
                              lift(flip(same_u),lambda a:self.f.index(x,a,D0)),
                              lift(same_d,lambda e:self.f.index(x,u,e)))
                    return L(e,lr)
                return wrap_ex(record,[X,U,D0,V0,H0,K0],chosen)
            clear=prove_by_contra(old.f,get(old,r,earlier),pa(15,s))
            return give(self.fresh(i,j,s),z,self.smaller(x,v,lx,lv),pair(hit,clear))
        return get(valid,v,marked)

    def theorem(self,rule,laws,fn):
        R,F=self.R,self.C.factors
        i,j,f,x,u,d=vs(6780,6)
        li0,lj=given([LT(i,j),LT(j,R.M)])
        li=lt_trans(li0,lj)
        lx,lu,ld,off=given([LT(x,self.p),LT(u,self.p),LT(d,self.q),-F.zero(f,x)])
        s=self.f.index(x,u,d)
        agree=hyp(AND(R.edge(s,i),R.edge(s,j)))
        pair0=self.f.pair_at(x,u)
        pos=self.C.high[2]
        _,hi=D.under(self.p,pair0,pos,x,u,lu,lift(pa(12,x,self.p),lambda z:add(z,u)))
        pair_bound=lt_le(hi,D.times_l(pos,D.discard(x,self.p,lx)))
        ls=R.in_range(pair0,pair_bound,d,ld)
        def survived(X):
            _,_,c,lc,t,lt,h,lh,entry=X
            choices=proj(many(laws,(c,lc),(t,lt)),1)
            picked=split(entry,3)[2]
            return split(use(inst(choices,h,lh),picked),6)[1]
        def collision(X,pr):
            k,lk=X[:2]
            def other(Y,read):
                eq=R.same(Y,X)[2]
                return rw(eq,lambda h:R.reading(h,s),read)
            return R.from_row(k,lk,s,ls,pr,other)
        def first(A):
            def second(B):
                h,lh=A[6:8]
                k,lk=B[6:8]
                same=hyp(EQ(h,k))
                forced=use(proj(R.compare(A,B),1),same)
                distinct=prove_by_contra(same.f,H(flip(forced),li0),pa(15,i))
                code=law(rule,R.rows.x,h,lh,k,lk,survived(A),survived(B),distinct)
                def point(lf,data):
                    degree,ordinary=split(data)
                    regular=use(inst(ordinary,x,lx),off)
                    both=pair(collision(A,proj(agree,0)),collision(B,proj(agree,1)))
                    label=use(many(regular,(u,lu),(d,ld)),both)
                    fresh=self.make_fresh(A,B,fn,x,u,d,lx,lu,ld,both,label)
                    at0=intro_all([(u,self.p),(d,self.q)],intro(agree.f,fresh))
                    result=intro_all([(x,self.p)],intro(off.f,at0))
                    target=Bex(f,F.U,AND(F.at_degree(f,F.d),result.f))
                    return give(target,f,lf,pair(degree,result))
                return get(code,f,point)
            return R.unpack(j,lj,vs(2699,3),second)
        result=R.unpack(i,li,vs(2696,3),first)
        return intro_all([(j,R.M),(i,j)],result)


def prove(C):
    from enumeration import build, Enumeration, Branches
    from fibers import Fibers, Products, Roots, Stored, Bits, dy
    from occupied_cells import OccupiedCells
    s=Stored(C.kit)
    K,A,base=vs(7698,3)
    x,b,t=vs(7835,3)
    N,k,B,field,C.codes,d,r0=vs(2702,7)
    r=V(7470)
    q=sq(K)
    fq,fb=given([s.b.place(r,q),s.b.place(k,B)])
    f=OccupiedCells(C,K,A,base)
    f.prepare()
    F=C.factors=Roots(C,d,r0)
    kh=hyp(LE(K,C.H))
    cap,laws=build(f,kh)
    rows=Branches(f,x,b,t)
    board=Enumeration(rows,C.family(laws)(x,b,t))
    M=V(4002)
    R=ProductRows(board,M,field)
    C.edge=R.edge
    product0=Products(s,sq(sq(C.H)),q,r,B,k,field,fq,fb)
    G=R.shear=Fibers(C,f.N,t,f.palette,product0)
    G.prepare()
    rule=G.theorem(F,f.select,Bits(C))
    final=board.col.given(board.limit,M)
    R.bind(board.theorem(cap),final)
    label=ProductLabels(R,N)
    fn,_=R.functions()
    proof=label.theorem(rule,rows.laws(),fn)
    guards=[f.positive,kh,f.pad.pos,f.pad.disjoint,rows.pos,dy(t),fq,fb,label.factor,
            f.palette.separation(F),product0.defined(),product0.cancel()]
    args=[K,A,base,*f.args(),x,b,t,N,k,B,field,C.codes,d,r0,r,F.degree,F.zeros]
    return close(args,guards,pack(f.laws,laws,claim([final],proof)))


if __name__=='__main__':
    from applied import Applied
    export(prove,*sys.argv[1:],sums=Applied)

"""One shear per section. The polynomial is evaluated on the high quotient."""
from products import Products
from slots import only_first
from triple import split_digit
from survivors import interval,Survivors
from colours import Palette
from roots import Roots
from occupied_cells import Applied,Bits
from mask_digit import Stored
from short import *


class Shear:
    def __init__(self,C,N,t,palette,products):
        self.C,self.N,self.t,self.palette,self.f=C,N,t,palette,products
        self.p,self.q,self.B=products.p,products.q,products.B
        self.P,self.S=sq(self.p),mul(sq(self.p),self.q)
        self.pt=hyp(LT(W.Z,t))
        self.pq=parts(products.top_q,[0,0])

    def prepare(self):
        self.f.prepare()
        defined=hyp(self.f.defined())
        self.total=self.f.total(defined)
        self.perm=self.f.permutation()
        self.available=self.f.available(defined)
        self.charge=self.f.charge(hyp(self.f.cancel()))
        self.resolved=self.determined()
        self.single=self.unique_reading()

    def cut(self,h,z,e,r):return EQ(h,add(mul(self.t,add(mul(self.q,z),e)),r))

    def evaluated(self,h,x,a,e):
        z,r=vs(2564,2)
        return some([(z,self.N),(r,self.t)],AND(self.cut(h,z,e,r),self.palette.paint(x,z,a)))

    def pair_at(self,x,u):return add(mul(x,self.p),u)

    def index(self,x,u,d):return add(mul(self.pair_at(x,u),self.q),d)

    def reading(self,h,s):
        x,u,d,a,e=vs(2566,5)
        data=conj(EQ(s,self.index(x,u,d)),self.evaluated(h,x,a,e),self.f.read(a,e,u,d))
        return some([(x,self.p),(u,self.p),(d,self.q),(a,self.p),(e,self.q)],data)

    def readable(self):
        h,b,d,e=vs(8083,4)
        def at0(v):return self.reading(h,add(mul(b,self.q),v))
        only=Ball(e,self.q,IF(at0(e),EQ(e,d)))
        return every([(h,self.N),(b,self.P)],Bex(d,self.q,AND(at0(d),only)))

    def split(self,h,lh,vars0,fn):
        t,q=self.t,self.q
        c,r,z,e=vars0
        def divide(_,lr,eq):
            low,high=D.under(t,h,self.pt,c,r,lr,eq)
            def second(_,le,other):
                sub,_=D.under(q,c,self.pq,z,e,le,other)
                chain0=le_le(D.factor(self.pt,c),low)
                small=le_lt(le_le(le_le(D.factor(self.pq,z),sub),chain0),lh)
                row=trans(eq,lift(other,lambda k:add(mul(t,k),r)))
                return fn(z,small,e,le,r,lr,row)
            return wrap_ex(at(use(at(D.div,q),self.pq),c),[z,e],second)
        return wrap_ex(at(use(at(D.div,t),self.pt),h),[c,r],divide)

    def parts_equal(self,h,z,e,r,le,lr,cut0,Z,E,R0,lE,lR,cut1):
        m,n=add(mul(self.q,z),e),add(mul(self.q,Z),E)
        eq,_=split_digit(self.pt,m,n,r,R0,lr,lR,trans(flip(cut0),cut1))
        return split_digit(self.pq,z,Z,e,E,le,lE,eq)

    def determined(self):
        h,x,a,e,b,d,z,r,w,v=vs(2571,10)
        before,after,le,ld=given([self.evaluated(h,x,a,e),self.evaluated(h,x,b,d),
                                  LT(e,self.q),LT(d,self.q)])
        def first(_,lr,data):
            cut0,paint=split(data)
            def second(_,lv,part):
                cut1,other=split(part)
                same,digit=self.parts_equal(h,z,e,r,le,lr,cut0,w,d,v,ld,lv,cut1)
                moved=rw(same,lambda k:self.palette.paint(x,k,a),paint)
                return pair(only_first(a,b,moved,other),digit)
            return wrap_ex(after,[w,v],second)
        return close([h,x,a,e,b,d],[le,ld,before,after],wrap_ex(before,[z,r],first))

    def recover(self,h,x,u,d,lu,ld,hit,vars0,fn):
        y,v,g,a,e=vars0
        def witness(ly,lv,lg,la,le,data):
            eq,here,read0=split(data,3)
            def compare(pos,i,j,r,s,lr,ls,e):
                n=D.data(pos)[1]
                def swap(b,t):return lift(pa(12,b,n),lambda z:add(z,t))
                aligned=combine(flip(swap(i,r)),e,swap(j,s))
                return split_digit(pos,i,j,r,s,lr,ls,aligned)
            same,digit=compare(self.pq,self.pair_at(x,u),self.pair_at(y,v),d,g,ld,lg,eq)
            point,multiplier=compare(self.C.high[2],x,y,u,v,lu,lv,same)
            record=rw(flip(point),lambda z:self.evaluated(h,z,a,e),here)
            out=rw(flip(digit),lambda z:self.f.read(a,e,v,z),read0)
            final=rw(flip(multiplier),lambda z:self.f.read(a,e,z,d),out)
            return fn(a,la,e,le,record,final)
        return wrap_ex(hit,vars0,witness)

    def from_eval(self,h,x,u,d,lx,lu,ld,a,la,e,le,eval0,value):
        s=self.index(x,u,d)
        args=[(x,lx),(u,lu),(d,ld),(a,la),(e,le)]
        return put(self.reading(h,s),args,pack(refl(s),eval0,value))

    def unique_reading(self):
        h,x,u,d,g=vs(2581,5)
        lu,ld,lg,one,two=given([LT(u,self.p),LT(d,self.q),LT(g,self.q),
                               self.reading(h,self.index(x,u,d)),self.reading(h,self.index(x,u,g))])
        def first(a,la,e,le,p,w):
            def second(b,lb,f,lf,v,y):
                same,digit=split(law(self.resolved,h,x,a,e,b,f,le,lf,p,v))
                moved=rw(flip(same),lambda z:self.f.read(z,f,u,g),y)
                rule=law(self.perm,a,u,e,le,f,lf,d,ld,g,lg,w,moved)
                return use(proj(rule,0),digit)
            return self.recover(h,x,u,g,lu,lg,two,vs(2591,5),second)
        ans=self.recover(h,x,u,d,lu,ld,one,vs(2586,5),first)
        return close([h,x,u,d,g],[lu,ld,lg,one,two],ans)

    def frequency(self,defined):
        h,b,d,g=vs(8083,4)
        x,u,a=vs(2596,3)
        lh,lb=given([LT(h,self.N),LT(b,self.P)])
        def pair_rule(_,lu,eq):
            low,_=D.under(self.p,b,self.C.high[2],x,u,lu,eq)
            big=hyp(LE(self.p,x))
            lx=prove_by_contra(big.f,lb,le_le(D.times_l(self.C.high[2],big),low))
            at0=trans(eq,lift(pa(12,self.p,x),lambda z:add(z,u)))
            def rule(m):
                hit=self.reading(h,add(mul(m,self.q),d))
                other=self.reading(h,add(mul(m,self.q),g))
                return Bex(d,self.q,AND(hit,Ball(g,self.q,IF(other,EQ(g,d)))))
            def digits(z,lz,e,le,r,lr,record):
                def chosen(la,paint):
                    data=put(self.evaluated(h,x,a,e),[(z,lz),(r,lr)],pair(record,paint))
                    def answer(ld,read0):
                        yes=self.from_eval(h,x,u,d,lx,lu,ld,a,la,e,le,data,read0)
                        other=hyp(self.reading(h,self.index(x,u,g)))
                        same=law(self.single,h,x,u,g,d,lu,hyp(LT(g,self.q)),ld,other,yes)
                        only=intro_all([(g,self.q)],intro(other.f,same))
                        return give(rule(self.pair_at(x,u)),d,ld,pair(yes,only))
                    return get(law(self.total,a,la,u,lu,e),d,answer)
                return self.palette.witness(defined,x,lx,z,lz,a,chosen)
            yes=self.split(h,lh,vs(2599,4),digits)
            return rw(flip(at0),rule,yes)
        result=wrap_ex(at(use(at(D.div,self.p),self.C.high[2]),b),[x,u],pair_rule)
        return check(self.readable(),intro_all([(h,self.N),(b,self.P)],result))

def prove(C):
    s=Stored(C.kit)
    N,t,r,q,k,B,base,addr=vs(2603,8)
    fq,fb=given([s.b.place(r,q),s.b.place(k,B)])
    f=Products(s,sq(sq(C.H)),q,r,B,k,base,fq,fb)
    palette=Palette(C,N,addr)
    view=Shear(C,N,t,palette,f)
    view.prepare()
    defined=hyp(palette.defined())
    freq=view.frequency(defined)
    guards=[fq,fb,view.pt,defined,f.defined()]
    return close([N,t,r,q,k,B,base,addr],guards,freq)


if __name__=='__main__':export(prove,*sys.argv[1:],sums=Applied)

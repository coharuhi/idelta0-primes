"""The monic band [H^4,2H^4) contains an irreducible binary polynomial."""
from primary_mass import Mass,first_unique,Book,Applied
from primary_columns import Tags
from primary_rows import primary,slot,irreducible
from binary_field import modulus
from short import *


class Existence(Mass):
    def tag(self,j,y):
        m,H=self.m,self.C.H
        f,i,p,a=vs(4310,4)
        return some([(f,twice(m)),(i,m),(p,suc(f)),(a,H)],
                    conj(EQ(j,slot(m,f,i)),EQ(y,add(mul(H,p),a)),
                         primary(f,p),LE(m,f),self.b.place(a,i)))

    def identify(self,j,y,f,i,p,a,lf,la,ji,enc,prime,lo,place,old,tag):
        """Decode a repeated label using division by H and primary uniqueness."""
        m,H=self.m,self.C.H
        h,k,q,b=vs(4314,4)
        def found(lh,lk,lq,lb,data):
            jk,prior,other,low,where=split(data,5)
            right0=D.under(H,y,self.C.hp,p,a,la,enc)
            left0=D.under(H,y,self.C.hp,q,b,lb,prior)
            same=D.compare(self.C.hp,q,p,*left0,*right0)
            fix=combine(flip(prior),enc,lift(flip(same),lambda t:add(mul(H,t),a)))
            indices=cancel_left(fix,b,a)
            masks=first_unique(k,i,rw(indices,lambda t:self.b.place(t,k),where),place)
            owner=rw(same,lambda t:primary(h,t),other)
            same_f=law(self.same_primary,p,twice(m),h,f,lf,m,add_pos_left(m,self.pm),
                       owner,prime,pack(self.dm,low,lh),pack(self.dm,lo,lf))
            return combine(jk,lift(same_f,lambda t:slot(m,t,k)),lift(masks,lambda t:slot(m,f,t)),flip(ji))
        return wrap_ex(tag,[h,k,q,b],found)

    def exists(self,large,short):
        C,b,m,height=self.C,self.b,self.m,self.C.H
        s=sq(height)
        N=mul(height,twice(s))
        bound=D.mul_l(C.high[1],D.mul_lt(large,C.hp))
        size=L(C.norm(D.data(bound)[0],N),H(C.norm(D.data(bound)[1],m),bound))
        length=le_le(weak_lt(size),self.lm)
        codes=Tags(C,'used prime and position pairs',self.tag)
        absent=hyp(-modulus(m))
        j,f,i,p,a,z=vs(4320,6)
        hit=hyp(self.big.pred(j))
        def top(lf,li,data):
            ji,lab,lo=split(data,3)
            def support(lp,record):
                prime,di,_=split(record,3)
                # The supporting prime is proper in the absence of an irreducible.
                equal=D.anti(D.from_succ(p,f,lp),hyp(LE(f,p)))
                irr=rw(equal,irreducible,proj(prime,0))
                bad=give(modulus(m),f,lf,pair(lo,irr))
                proper=prove_by_contra(LE(f,p),bad,absent)
                small=law(self.small_prime,s,f,p,C.high[1],prime,pack(self.dm,lo,lf),proper)
                def exponent(la,place):
                    def too_high(ge):
                        le=self.g.monotone(self.v,a,m,i,self.top,place,ge)
                        return le
                    less=prove_by_contra(LE(self.v,a),li,too_high(hyp(LE(self.v,a))))
                    short0=lt_le(less,short)
                    y=add(mul(height,p),a)
                    upper=H(flip(D.succmul(height,p)),D.add_l(mul(height,p),short0))
                    ly=lt_le(upper,D.times_l(C.hp,D.discard(p,twice(s),small)))
                    enc=refl(y)
                    label=put(self.tag(j,y),[(f,lf),(i,li),(p,lp),(a,short0)],pack(ji,enc,prime,lo,place))
                    def unique(r,other):
                        return self.identify(j,y,f,i,p,a,lf,short0,ji,enc,prime,lo,place,r,other)
                    return codes.fresh(j,N,y,ly,label,unique)
                return get(law(self.places.exponents,i,di),a,exponent)
            return get(lab,p,support)
        new=intro_all([(j,self.width)],intro(hit.f,wrap_ex(hit,[f,i],top)))
        bound=codes.bound(W.Z,N,length,self.width,self.top_count,self.big,new)
        def final(A):
            impossible=le_le(take(self.many,A),take(bound,A))
            return prove_by_contra(absent.f,size,impossible)
        result=read([(self.top_count,self.width,z)],final)
        stats('irreducible in the requested monic band')
        return result


def demo(C):
    b=Book(C.kit/'capacity.lk')
    v=V(4180)
    m=sq(sq(C.H))
    two,top,large,short=given([LE(twice(W.O),m),b.place(v,m),LT(twice(W.O),C.H),LE(v,C.H)])
    t=Existence(C,b,v,two,top)
    t.count_top()
    return close([v],[two,top,large,short],t.exists(large,short))


if __name__=='__main__':export(demo,*sys.argv[1:],sums=Applied)

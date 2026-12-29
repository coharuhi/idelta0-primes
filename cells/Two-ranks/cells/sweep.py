"""A path through the cell averages. The labels of the previous merge
go from free to frozen. The source digit of the next merge goes from frozen
to free. The two ranks are always free."""
from maincell import *


def masked(j,t,x,a,z):
    # Low 2*kbits bits of the mask are the two ranks. The next tagbits
    # bits apply to the tag used in the previous merge (j>0).
    # The next ell bits apply to the source digit to discard (j<J).
    def tag(i,k):
        return ex(J,lambda l:And(eq(j,plus(l)),lt(k,tagbits),le(t,k),
                         eq(i,sm(tw(kbits),Jbits,mul(l,tagbits),k))))
    def retire(i,k):
        return ex(ell,lambda l:And(lt(j,J),eq(k,add(tagbits,l)),lt(k,t),
                                   eq(i,sm(tw(kbits),mul(j,ell),l))))
    def at(i):
        def flip(k):
            return both(either(tag(i,k),retire(i,k)),bit(a,add(tw(kbits),k),O))
        applies=either(both(lt(i,tw(kbits)),bit(a,i,O)),ex(width,flip))
        return ex([two,two,two],lambda u,y,b:And(bit(x,i,u),bit(z,i,y),parity(add(u,b),y),
                                                 iff(eq(b,O),applies)))
    return mark('mask at the cut',all0(H,at))


# width=3v, so it accommodates tagbits + ell and the two ranks.
span=add(tagbits,ell)
unit=sq(cube(p))
cost=V(32)
gap0=V(33)
mvar=V(105)


def table(j,t,m):
    def rowcount(a,u):
        def weight(i,w):
            return ex([X,X],lambda x,z:And(generated(i,x),masked(j,t,x,a,z),
                       lt(w,two),iff(cell(j,z),eq(w,O))))
        return cnt(cube(p),u,weight)
    return mark('count over masks and samples',cnt(cube(p),m,rowcount))


def value(j,t):
    pay=add(mul(mul(three,j),unit),mul(t,cost))
    return mark('lower bound',some(mvar,radix,both(table(j,t,mvar),
                         le(mul(K,unit),add(mul(K,mvar),pay)))))


def given():
    j,t,z=V(100),V(101),V(106)
    def step(x,y,loss):
        return imp(table(j,t,z),some(mvar,radix,both(table(x,y,mvar),
                   le(mul(K,z),add(mul(K,mvar),loss)))))
    flip=Forall(j,Forall(t,Forall(z,imp(le(j,J),imp(lt(t,span),
                                        imp(lt(z,radix),step(j,plus(t),cost)))))))
    merge_step=step(plus(j),Z,tw(unit))
    merge=Forall(j,Forall(z,imp(lt(j,J),imp(lt(z,radix),change(merge_step,t,span)))))
    end=Forall(z,imp(lt(z,radix),imp(table(J,span,z),
                 le(add(mul(K,z),mul(gap0,unit)),mul(K,unit)))))
    return [lt(Z,unit),lt(unit,radix),le(mul(span,cost),unit),
            lt(plus(mul(three,J)),gap0),table(Z,Z,unit),flip,merge,end]

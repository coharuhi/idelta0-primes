"""One field supplies multiplication and the polynomial division conditions."""
from horner_division import Division,Book,Radix,FieldProducts
from field_columns import FieldTuning,four0
from roots import Roots
from short import *


class Polynomials(Roots):
    vector_type=Division

    def __init__(self,C,d,r):
        b=Book(C.kit/'capacity.lk')
        self.vec=self.vector_type(b,Radix(b,0),V(6480),four0(V(8163)),V(6551),C.codes,sq(sq(C.H)))
        super().__init__(C,d,r)

    def at_degree(self,f,d):return self.vec.degree(f,d)
    def zero(self,f,y):return self.vec.vanishes(f,y)


class Algebra:
    roots_type=Polynomials
    products_type=FieldProducts

    def guards(self):
        v=self.C.factors.vec
        f=self.products
        return [*super().guards(),v.field_place,hyp(EQ(add(f.r,f.k),v.v))]

    def criteria(self):
        facts=super().criteria()
        roots=self.C.factors
        ops=roots.vec.ops
        for rule in (roots.empty,roots.factor):facts.remove(rule)
        assert facts[:2]==given([self.products.defined(),self.products.cancel()])
        return [ops.field,ops.xor,*facts[2:]]

    def complete(self,proof):
        proof=super().complete(proof)
        roots=self.C.factors
        v=roots.vec
        f=self.products
        reduced=cut(f.total_product(v.ops),cut(f.cancellation(v.ops),proof))
        empty=check(roots.empty.f,v.constant())
        division=check(roots.factor.f,v.division(roots.max))
        shape=mul(v.c,v.v)
        room=L(self.C.norm(shape,mul(v.v,v.c)),hyp(LT(shape,v.d)))
        result=cut(room,cut(empty,cut(division,reduced)))
        stats('field multiplication and Horner division in the full collision proof')
        return result


class AlgebraTuning(FieldTuning):
    def __init__(self,b):
        super().__init__(b)
        self.count+=2

    def assemble(self,*args):
        facts=super().assemble(*args)
        pl=self.footprint[1]
        from reader_sizes import ReaderSizes
        power=ReaderSizes(self.g).power(self.h,self.H0,pl,2)
        return [*facts,power,refl(four0(self.h))]

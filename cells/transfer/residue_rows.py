"""Use the same explicit polynomial residue graphs throughout the merger."""
from binary_field import BinaryField,install,modulus,irreducible
from short import *


class ResidueRows:
    def __init__(self,C):
        install()
        super().__init__(C)

    def criteria(self):
        facts=super().criteria()
        ops=self.C.factors.vec.ops
        assert facts[:2]==[ops.field,ops.xor]
        return [hyp(modulus(self.p)),*facts[2:]]

    def complete(self,proof):
        proof=super().complete(proof)
        v=self.C.factors.vec
        field=BinaryField(v.b,v.bits,self.p,v.v)
        laws,digits=field.laws(self.C.kit)
        size=check(field.size.f,lt_le(next_gt(W.O),self.isolation.two))
        supplied=cut(size,cut(laws,cut(digits,proof)))
        def got(hi,data):
            lo,prime=split(data)
            return cut(lo,cut(hi,cut(prime,supplied)))
        step=get(hyp(modulus(self.p)),field.f,got)
        stats('replace both operation graphs by arithmetic modulo a binary polynomial')
        return step

"""Close the last arithmetic hypothesis and eliminate the numerical witnesses."""
from irreducible_merge import main,residues,finish_history
import sys


def proved(base):
    from primary_prime import Existence
    from binary_field import modulus
    from column_room import next_slots
    from short import W,LE,LT,mul,suc,twice,hyp,check,cut,D,pa,le_le,le_lt,lt_le,at,right,next_gt,stats

    class WithPrime(residues(base)):
        def criteria(self):
            required,*others=super().criteria()
            assert required.f==modulus(self.p)
            return others

        def complete(self,proof):
            proof=super().complete(proof)
            C=self.C
            vec=C.factors.vec
            v,r=vec.v,self.r
            room=hyp(LE(mul(v,suc(r)),C.H))
            positive=check(LT(W.Z,v),self.long_edit.inputs()[1])
            short=le_le(right(pa(12,suc(r),v),D.factor(at(D.zgt,r),v)),room)
            base=C.derive(twice(W.O),next_slots(self.slot_bits),pa(5,self.slot_bits),pa(5,twice(W.O)))
            below=le_le(base,self.range_facts()[1])
            large=lt_le(le_lt(below,next_gt(r)),le_le(D.factor(positive,suc(r)),room))
            field=Existence(C,vec.b,v,self.isolation.two,vec.field_place)
            field.count_top()
            prime=check(modulus(self.p),field.exists(large,short))
            result=cut(prime,proof)
            stats('discharge the last polynomial condition')
            return result
    return WithPrime


def project(C,source):
    from short import W,V,split,wrap_ex,at,gen,stats
    tuned=finish_history(C,source)
    n=V(141)
    def witnesses(th):
        if th.f>0 and W.expr[th.f][0]=='E':
            return W.unpack(th,W.expr[th.f][1],witnesses)
        frame=split(th,9)[-1]
        def inside(lh,lb,lm,data):
            result=split(data,3)[2]
            while result.f<0 and W.expr[-result.f][0]=='E':
                result=at(result,W.Z)
            return result
        return wrap_ex(frame,[C.h,C.B,C.m],inside)
    conclusion=gen(n,witnesses(at(tuned,n)))
    stats('free-relation collision with no auxiliary parameters')
    return conclusion


if __name__=='__main__':main(*sys.argv[1:],extend=proved,finalize=project)

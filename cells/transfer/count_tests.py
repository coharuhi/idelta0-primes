"""Evaluate the two numerical digit tests from the incidence counts."""
from digit_step import *
from triple import split_digit


class CountTests:
    def digit_pred(self,post,i):
        b,t,d,a=vs(7840,4)
        q,M=self.q,self.M
        row=self.row(t) if post else self.child(t)
        start=mul(t,q) if post else self.old_index(b,t)
        args=[(t,self.S)] if post else [(b,self.P),(t,q)]
        return some([*args,(d,q),(a,self.C.B)],
                    conj(EQ(i,add(start,d)),row.graph(M,a),test(self.K,a,d)))

    def prepare_arrays(self):
        C=self.C
        self.test_laws=[C.sum('numerical digit test',[],self.ll,self.digit_bit(k),1)
                        for k in (False,True)]
        self.counts=[C.family(p)() for p in self.test_laws]

    def digit_count(self,post):return self.counts[post]

    def unpack_index(self,a,b,r,s,lr,ls,e):
        # The numerical order uses a*q+r. Division uses q*a+r.
        def swap(k,u):return lift(pa(12,k,self.q),lambda z:add(z,u))
        aligned=trans(flip(swap(a,r)),trans(e,swap(b,s)))
        return split_digit(self.positive,a,b,r,s,lr,ls,aligned)

    def verify_links(self):
        b,t,a,d=vs(4721,4)
        g,s,e,v=vs(7844,4)
        q,K,M=self.q,self.K,self.M
        lb,lt,ld=given([LT(b,self.P),LT(t,q),LT(d,q)])
        before=self.digit_pred(False,add(self.old_index(b,t),d))
        A0=self.child(t).given(M,a)
        def unpack(lg,ls,le,lv,data):
            eq,read0,yes=split(data,3)
            left,right=add(mul(b,q),t),add(mul(g,q),s)
            digit,last=self.unpack_index(left,right,d,e,ld,le,eq)
            _,child=self.unpack_index(b,g,t,s,lt,ls,digit)
            other=rw(flip(child),lambda z:self.child(z).graph(M,v),read0)
            same=self.child(t).same(M,(v,lv,other),A0)
            accept=rw(same,lambda z:test(K,z,e),yes)
            return rw(flip(last),lambda z:test(K,a,z),accept)
        result=wrap_ex(hyp(before),[g,s,e,v],unpack)
        old=intro_all([(b,self.P),(t,q)],claim([A0],intro_all([(d,q)],intro(before,result))))
        lrow=hyp(LT(t,self.S))
        index=add(mul(t,q),d)
        A1=self.row(t).given(M,a)
        good=test(K,a,d)
        result=put(self.digit_pred(True,index),[(t,lrow),(d,ld),(a,A1[1])],
                   pack(refl(index),A1[2],hyp(good)))
        new=intro_all([(t,self.S)],claim([A1],intro_all([(d,q)],intro(good,result))))
        return [check(h.f,p) for h,p in zip(self.links(),[old,new])]


def prove(C):
    class Step(CountTests,DigitStep):pass
    t=Step(C)
    t.prepare_arrays()
    old,new=t.verify_links()
    value=apply(t.array_bound(),*t.requirements(),old,new)
    bound=close([],t.requirements(),value)
    return close([t.K,t.M,t.N],t.inputs,pack(t.laws[0],*t.test_laws,bound))


if __name__=='__main__':export(prove,*sys.argv[1:])

"""Audit both polynomial conditions and the pointwise value link."""
from audit_score_labels import *


class Competitors(ScoreLabels):
    def canonical(self,v):
        a=self.a
        z,=a.variables(3180,1)
        same=self.equivalent(self.entry(v),self.entry(z))
        return a.both(a.lt(a.zero,v),-a.some(z,v,a.both(a.lt(a.zero,z),same)))

    def reference(self,request,u):
        a=self.a
        z,=a.variables(3181,1)
        return a.both(request(u),-a.some(z,u,request(z)))

    def trial_value(self,v,x,z):return self.a.both(self.canonical(v),self.value(v,x,z))

    def root(self,request,v,x):
        a=self.a
        u,z=a.variables(3182,2)
        hit=a.conj(self.reference(request,u),self.canonical(u),-a.eq(v,u),
                   self.value(v,x,z),self.value(u,x,z))
        return a.both(self.canonical(v),a.some(u,self.U,a.some(z,self.p,hit)))

    def statement(self,request,ask,d,u):
        a,p,U=self.a,self.p,self.U
        v,w,f,x,t,m=a.variables(6726,6)
        root=lambda c,i:self.root(request,c,i)
        z,=a.variables(6225,1)
        active=lambda c:a.some(z,p,root(c,z))
        cover=a.every(x,p,a.imp(root(v,x),self.vanishes(f,x)))
        reps=a.every(v,U,a.some(f,U,a.both(self.degree(f,d),cover)))
        def charge(i):
            score=lambda c:self.bits.iff(ask(i),self.prediction(c,i))
            return a.imp(self.bits.iff(score(v),score(w)),self.fresh(v,w,i))
        first=a.every(t,self.P,charge(t))
        second=a.every(x,p,a.imp(-self.vanishes(f,x),a.every(m,p,charge(self.address(x,m,True)))))
        both=a.some(f,U,a.conj(self.degree(f,d),first,second))
        case=a.close([],[active(v),active(w),-a.eq(v,w)],both)
        pairs=a.every(v,U,a.every(w,U,case))
        s,y,k=a.variables(6415,3)
        hs=[a.lt(a.zero,k),self.trial_value(k,s,y),-a.eq(k,u)]
        competitors=a.every(k,U,a.close([],hs,root(k,s)))
        row=a.every(s,p,a.some(y,p,a.both(self.trial_value(u,s,y),competitors)))
        link=a.close([],[self.reference(request,u),self.canonical(u)],row)
        return a.conj(reps,pairs,a.every(u,U,link))


if __name__=='__main__':
    if not __debug__:raise SystemExit('enable assertions')
    a=Syntax()
    args=a.variables(3053,5)
    vec=Competitors(a,BitSyntax(a),*args)
    d,u=a.variables(3189,2)
    result=vec.statement(lambda v:a.rel(a.zero,v),lambda t:a.rel(a.one,t),d,u)
    hs=[*vec.inputs(),vec.ops.axioms(),vec.ops.xor(vec.v),a.lt(a.zero,vec.c),a.le(vec.c,d)]
    assert a.read(sys.argv[1])==a.close([*args,d],hs,result)
    print('Competitor roots, agreement labels and evaluation links use the same canonical code.')

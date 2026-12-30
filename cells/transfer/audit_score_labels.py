"""Recognize one shared fresh-label budget for both halves of a score."""
from audit_multiplier import *


class ScoreLabels(Multiplier):
    def __init__(self,*args):
        super().__init__(*args)
        self.P=self.a.sq(self.p)

    def index(self,x,u):return self.a.add(self.a.mul(x,self.p),u)
    def address(self,x,u,post):
        low=self.index(x,u)
        return self.a.add(self.P,low) if post else low

    def exists(self,args,body):
        for x in reversed(args):body=self.a.some(x,self.p,body)
        return body

    def value(self,v,x,z):return self.evaluate(self.entry(v),x,z)

    def prediction(self,v,t):
        a=self.a
        x,u,z=args=a.variables(3150,3)
        here=a.either(*(a.eq(t,self.address(x,u,b)) for b in (False,True)))
        return self.exists(args,a.conj(here,self.value(v,x,z),self.signal(z,u,a.zero)))

    def mark(self,v,w,t,z):
        a=self.a
        x,u,r,c,d=args=a.variables(3153,5)
        def side(b):return a.both(a.eq(t,self.address(x,u,b)),self.token(c,d,u,r,b))
        values=[self.value(v,x,c),self.value(w,x,d)]
        return self.exists(args,a.conj(a.eq(z,self.index(x,r)),*values,a.either(side(False),side(True))))

    def fresh(self,v,w,t):
        a=self.a
        s,z=a.variables(3158,2)
        hit=lambda i:self.mark(v,w,i,z)
        return a.some(z,self.P,a.both(hit(t),-a.some(s,t,hit(s))))

    def charges(self,ask,v,w):
        a=self.a
        t,x,u,z=a.variables(3172,4)
        def charge(i):
            score=lambda c:self.bits.iff(ask(i),self.prediction(c,i))
            return a.imp(self.bits.iff(score(v),score(w)),self.fresh(v,w,i))
        distinct=a.every(z,self.p,-a.both(self.value(v,x,z),self.value(w,x,z)))
        second=a.imp(distinct,a.every(u,self.p,charge(self.address(x,u,True))))
        return a.both(a.every(t,self.P,charge(t)),a.every(x,self.p,second))


if __name__=='__main__':
    if not __debug__:raise SystemExit('enable assertions')
    a=Syntax()
    args=a.variables(3053,5)
    vec=ScoreLabels(a,BitSyntax(a),*args)
    v,w=a.variables(3176,2)
    result=vec.charges(lambda t:a.rel(t,a.zero),v,w)
    assert a.read(sys.argv[1])==a.close([*args,v,w],[*vec.inputs(),vec.ops.axioms(),vec.ops.xor(vec.v)],result)
    print('Every first-half agreement and every second-half agreement off the coincidences has a fresh label.')

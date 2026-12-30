"""Audit the short shifts, matching prior pairs and one arithmetic key."""
from audit_seed_action import Seed, Syntax
import sys


class Steps(Seed):
    def __init__(self,a):
        super().__init__(a)
        self.Y,self.short=a.variables(7350,2)
        self.size=a.mul(self.radix,a.sq(self.width))
        self.top=a.change(self.hypotheses[0],{self.X:self.Y,self.H:self.steps})
        self.shape=a.eq(a.mul(self.size,self.width),self.steps)
        self.limit=a.mul(self.tests,self.Y)

    def toggle(self,f,g):return self.iff(f,-g)
    def beta(self,i,u):return self.a.rel(self.a.add(self.short,i),u)
    def digit(self,y,t):return self.bit(self.Y,y,t)

    def test(self,i,f,y,u,kind):
        a=self.a
        t,v=a.variables(1915,2)
        B=a.variables(1970,3)
        w=self.V(7104)
        p=a.add(a.mul(self.size,t),self.evaluate(B,t))
        chosen=a.both(a.lt(p,i),self.beta(p,u))
        seed=self.toggle(self.digit(y,p),chosen)
        if kind=='next':seed=self.toggle(a.eq(p,i),seed)
        if kind=='last':seed=self.toggle(a.eq(a.inc(p),i),seed)
        agree=self.iff(self.bit(self.domain,v,t),seed)
        output=a.some(v,self.domain,a.both(a.every(t,self.width,agree),a.rel(self.rule,v)))
        row=a.both(a.eq(t,self.evaluate(B,self.radix)),output)
        for q in reversed(B):row=a.some(q,self.radix,row)
        return self.hit(f,a.every(t,self.H,self.iff(self.bit(self.X,w,t),row)))

    def tail(self,i,y,z):
        a=self.a
        t=self.V(7360)
        return a.every(t,self.steps,a.imp(a.le(i,t),self.iff(self.digit(y,t),self.digit(z,t))))

    def initial(self):
        a=self.a
        y,z=a.variables(7361,2)
        return a.close([y,z],[a.lt(y,self.Y),a.lt(z,self.Y),self.tail(a.zero,y,z)],a.eq(y,z))

    def pair(self,w,x,y,z):
        a=self.a
        def way(t,u):return a.both(a.imp(w,t),a.imp(x,u))
        return a.either(way(y,z),way(z,y))

    def pairing(self):
        a=self.a
        i,y,z,v,_,c,d,f,u=a.variables(7367,9)
        def now(t,k):return self.test(a.inc(i),f,t,u,k)
        def old(t):return self.test(i,f,t,u,'plain')
        one=self.pair(now(y,'plain'),now(y,'last'),old(y),old(v))
        two=self.pair(old(c),old(d),now(z,'plain'),now(z,'last'))
        both=a.every(f,self.tests,a.every(u,self.P,a.both(one,two)))
        result=a.conj(self.tail(i,y,c),self.tail(i,v,d),both)
        for t in (d,c,v):result=a.some(t,self.Y,result)
        conditions=[a.lt(i,self.steps),a.lt(y,self.Y),a.lt(z,self.Y),self.tail(a.inc(i),y,z)]
        return a.close([i,y,z],conditions,result)

    def code(self,y,f):return self.a.add(self.a.mul(self.tests,y),f)

    def answer(self,i,h,u,post,second):
        a=self.a
        z,r=a.variables(7356,2)
        yes=self.test(i,r,z,u,'next' if second!=post else 'plain')
        read=a.some(z,self.Y,a.some(r,self.tests,a.both(a.eq(self.code(z,r),h),yes)))
        return self.iff(read if second else -read,self.beta(i,u))

    def selection(self):
        a=self.a
        i,y,f,u=a.variables(7352,4)
        h=self.code(y,f)
        def side(post):
            def hit(b):return self.test(a.inc(i),f,y,u,'last' if b else 'plain')
            def correct(b):return self.answer(i,h,u,post,b)
            return self.pair(hit(post),-hit(not post),correct(False),correct(True))
        bound=a.lt(h,self.limit)
        tests=a.every(u,self.P,a.both(side(False),side(True)))
        return a.close([i,y,f],[a.lt(y,self.Y),a.lt(f,self.tests)],a.both(bound,tests))

    def statement(self):
        a=self.a
        args=[self.H,self.X,self.width,self.radix,self.rule,self.testbase,self.Y,self.short,self.steps]
        guards=[a.lt(a.zero,t) for t in (self.H,self.width,self.radix)]+[self.top,self.shape]
        return a.close(args,guards,a.conj(self.initial(),self.pairing(),self.selection()))


if __name__=='__main__':
    if not __debug__:raise SystemExit('enable assertions')
    a=Syntax()
    target=a.read(sys.argv[1])
    assert target==Steps(a).statement(),'wrong short sample statement'
    print('Initial equality, two earlier pairs and short key for both orientations confirmed.')

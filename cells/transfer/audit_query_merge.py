"""Reconstruct the signed test menu, both score counters and the two seed laws."""
from functools import lru_cache
from audit_word_merge import Audit as Previous
from audit_query_cell import QueryCell
import sys


class Audit(Previous):
    remaining=4

    def extra_menus(self,signed):return []

    def extra_templates(self):
        menu=QueryCell(self,self.base,self.stride,self.codes,self.steps,self.p)
        o,t=self.variables(3196,2)
        def correct(k,a,b,u,post):
            if k==2:
                x=self.add(self.mul(b,self.P),u)
                return self.sample.special(self.sample.correct(a,x,post))
            return self.stages.answer(a,b,u,bool(k),post)
        def signed(*args):return -self.nodes[self.pair(correct(*args))[0]][1]
        return [menu.read(o,t,fn) for fn in (correct,signed,*self.extra_menus(signed))]

    def transform(self,part):
        src=super().transform(part)
        *blocks,rest=self.unpair(src,8)
        hs=[]
        for _ in range(6):
            hs.append(-self.nodes[rest][1])
            rest=self.tail(rest)
        assert rest==self.wphp
        i,y,u,t=self.variables(3218,4)
        little,big=self.pair(self.template)
        key=self.tail(self.cons(little))
        packed=self.tail(self.cons(self.cons(self.tail(big))))
        short=self.change(key,{self.variables(8177,1)[0]:i,self.candidate:u})
        long=self.change(packed,{self.variables(3030,1)[0]:y,self.candidate:u})
        def exact(j,n,word,beta):
            hit=self.every(t,self.P,self.poly.bits.iff(beta,self.poly.prediction(u,t)))
            return self.every(j,n,self.every(u,self.codes,self.imp(word,hit)))
        beta=self.rel(self.sample.rule,self.add(self.mul(y,self.P),t))
        laws=[exact(i,self.steps,short,self.stages.beta(i,t)),exact(y,self.p,long,beta)]
        src=self.conj(*blocks,self.close([],[*hs[:2],*laws],rest))
        self.slice_template=long
        self.stage_template=short
        return self.with_queries(src,self.expanded[:2])

    def with_queries(self,src,menus):
        origin,=self.variables(6100,1)
        x,z=self.variables(3196,2)
        @lru_cache(None)
        def replace(k):
            if k<0:return -replace(-k)
            op,*args=self.nodes[k]
            if op=='v':return k
            if op=='R' and self.nodes[args[0]][0]=='+':
                loc,v=args
                _,o,t=self.nodes[loc]
                if o==origin or self.nodes[o][:2]==('+',self.base):
                    assert k==self.cell(o,t,v) and v in (self.zero,self.one)
                    return self.change(menus[int(v==self.one)],{x:o,z:t})
            return self.mk(op,*map(replace,args))
        out=replace(src)
        assert not self.free[abs(out)] & {3194,3195,3196,3197,6400}
        return out


if __name__=='__main__':
    if not __debug__:raise SystemExit('enable assertions')
    Audit().verify(sys.argv[1])

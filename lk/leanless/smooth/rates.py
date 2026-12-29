"""An ordinary interval tree for every flat sample, including both constants."""
from leanless.smooth.endpoints import *


class Rates(Endpoints):
    def position(self,l,a,v):
        p=V(1919)
        return AND(LE(add(l,a),self.n),Bex(p,self.B,AND(self.done(*self.row(l,a),p),I.floor(p,v))))

    def rates(self):
        n,B,M,C=self.n,self.B,self.M,self.C
        Z,O=W.Z,W.O
        l,a,u,v,w,p,q,y=vs(1930,8)
        d,e=vs(1940,2)
        legal=hyp(LE(add(l,a),n))
        pos=hyp(LT(Z,a))
        position=self.position
        def ready(lp,g):
            value=self.cap(self.row(l,a),M,pa(15,M),lp,g)
            found=law(self.floor0,p,value)
            goal=Bex(u,suc(C),position(l,a,u))
            def receive(lu,f):
                out=give(-W.expr[-position(l,a,u)][2],p,lp,pair(g,f))
                return give(goal,u,lu,pair(legal,out))
            return get(found,u,receive)
        total=close([l,a],[pos,legal],get(self.exists(self.row(l,a),M),p,ready))
        def compare(lp,f):
            g,r=split(f)
            def right0(lq,data):
                g0,r0=split(data)
                eq=self.same(self.row(l,a),M,lp,lq,g,g0)
                return law(self.floor1,p,u,v,r,rw(flip(eq),lambda z:I.floor(z,v),r0))
            return get(proj(hyp(position(l,a,v)),1),q,right0)
        out=get(proj(hyp(position(l,a,u)),1),p,compare)
        uniq=close([l,a,u,v],[pos,position(l,a,u),position(l,a,v)],out)
        ll=hyp(LT(l,n))
        def endpoint(lp,g):
            def set_value(yes):
                flag=R(l,column()) if yes else -R(l,column())
                exact=law(self.extreme[False,yes],l,p,ll,hyp(flag),lp,g)
                target=position(l,O,C if yes else Z)
                res=give(-W.expr[-target][2],p,lp,pair(g,exact))
                return intro(flag,pair(lt0(ll),res))
            return pair(set_value(True),set_value(False))
        unit=intro_all([(l,n)],get(self.exists(self.row(l,O),M),p,endpoint))
        ll0,rr0,tt0=map(hyp,[position(l,a,u),position(add(l,a),a,v),position(l,twice(a),w)])
        enough=proj(tt0,0)
        short=le_le(right(pa(3,twice(a),l),D.in_sum(twice(a),l)),enough)
        small=lt_le(add_pos_left(a,pos),short)
        good=lt_le(add_pos_left(l,twice_pos(pos)),enough)
        lab=label(n,l,twice(a))
        llab=pair_bound(suc(n),l,twice(a),n,at(D.zgt,n),good,under(short))
        h,r=vs(1942,2)
        def params(lh,lr,f):
            other=le_lt(D.from_succ(h,a,lh),small)
            match=law(self.equal,l,a,h,r,pos,enough,f)
            def first(ld,g0):
                gd,fd=split(g0)
                def second(le,g1):
                    ge,fe=split(g1)
                    def parent(lp,g2):
                        gp,fp=split(g2)
                        def mate(ly,gy):
                            equality=law(match,p,lp,y,ly,d,ld,e,le,gp,gy,gd,ge)
                            def side(x,lx,y0,ly0,p,lp,q,lq,g,g0):
                                cap=law(self.flat0,lab,llab,x,lx,y0,ly0,p,lp,q,lq,g,g0)
                                expanded=right(trans(pa(14,C,self.w,q),pa(3,mul(C,self.w),mul(C,q))),P.scale(C,cap))
                                return le_lt(expanded,D.add_l(mul(C,q),self.precise))
                            price=pair(side(Z,self.pn,h,other,p,lp,y,ly,gp,gy),side(h,other,Z,self.pn,y,ly,p,lp,gy,gp))
                            return law(self.rounded,p,y,d,e,u,v,w,equality,price,fd,fe,fp)
                        return get(self.exists(self.row(l,twice(a),h),M),y,mate)
                    return get(proj(tt0,1),p,parent)
                return get(proj(rr0,1),e,second)
            return get(proj(ll0,1),d,first)
        result=wrap_ex(law(self.shape,n,a,self.dy,pos),[h,r],params)
        step=close([l,a,u,v,w],[pos,ll0,rr0,tt0],result)
        k=V(1945)
        def constant(yes):
            test=Ball(k,n,R(k,column()) if yes else -R(k,column()))
            def got(lp,data):
                g,f=split(data)
                target=law(self.extreme[True,yes],p,hyp(test),lp,g)
                return law(self.floor1,p,v,C if yes else Z,f,target)
            out=get(proj(hyp(position(Z,n,v)),1),p,got)
            return intro(test,gen(v,intro(position(Z,n,v),out)))
        self.tree=pack(total,uniq,unit,step,pair(constant(False),constant(True)))
        return self


def simple(depth,name,cls=Rates):
    raw=build_count(name,depth)
    T=Tape(vs(650,4))
    n,u,M,c,w,C=vs(654,6)
    S=cls(T,n,sample_size(u)).widths().from_point().begin(raw,M,depth).tight()
    S.begin_tree(c,w,C).endpoints().join().rates()
    S.inputs=[*T.pars,n,u,M,c,w,C]
    S.hypotheses=[*T.assumptions,S.pn,S.high,S.wide,S.limit,S.dy,*S.main]
    return S


def test(depth):
    S=simple(depth,'rates')
    finish(close(S.inputs,S.hypotheses,S.tree))


if __name__=='__main__':test(int(sys.argv[1]))

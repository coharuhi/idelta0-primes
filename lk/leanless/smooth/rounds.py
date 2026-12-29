"""Rotate by the successive halves of n. A round compares two unordered
pairs in the two matching cosets. No sum over a coset occurs in this proof.
"""
from leanless.smooth.contract import *
from leanless.widths import dy
from concrete import logarithm


def log_conditions(log):
    x,k,j=vs(1310,3)
    total=A(x,IF(LT(W.Z,x),Bex(k,x,AND(log(x,k),A(j,IF(log(x,j),EQ(j,k)))))))
    x,k=vs(1440,2)
    rules=AND(log(W.O,W.Z),All([x,k],IF(log(x,k),AND(log(twice(x),suc(k)),log(suc(twice(x)),suc(k))))))
    return given([total,rules])


def as_residue(n,x,lx):
    q=V(2200)
    return pair(lx,give(Bex(q,suc(x),EQ(x,code(n,q,x))),W.Z,at(D.zgt,x),
           flip(combine(lift(pa(9,n),lambda i:add(i,x)),eq0(x)))))


def mod_one(x):
    q=V(2200)
    return pair(pa(6),give(Bex(q,suc(x),EQ(x,code(W.O,q,W.Z))),x,at(D.gt,x),
                            flip(trans(pa(1,mul(W.O,x)),eq1(x)))))


class Rounds:
    def __init__(self,a):
        self.a=a
        self.A=a.A
        self.norm,self.derive=a.norm,a.derive
        self.log=logarithm()
        self.total,self.rules=log_conditions(self.log)
        self.dy=hyp(dy(self.A.n))

    def cost(self,k):
        A=self.A
        return mul(k,twice(mul(A.m,A.w)))

    def good(self,s,k,v):
        A=self.A
        l,x,y,b,p,q=vs(540,6)
        return every([(l,A.d),(x,A.n),(y,A.n),(b,v),(p,A.B),(q,A.B)],
            chain(red(v,x,b),red(v,y,b),A.C(s,l,x,A.m,p),A.C(s,l,y,A.m,q),
                LE(mul(A.r,p),add(mul(A.r,q),self.cost(k)))))

    def span(self,s,j):
        A=self.A
        l,x,y,b,p,q=vs(540,6)
        return every([(l,A.d),(x,A.n),(y,A.n),(p,A.B),(q,A.B)],
            chain(A.C(s,l,x,A.m,p),A.C(s,l,y,A.m,q),
                LE(mul(A.r,p),add(mul(A.r,q),self.cost(j)))))

    def initial(self):
        A=self.A
        s=V(546)
        l,x,y,b,p,q=vs(540,6)
        n,m,r=A.n,A.m,A.r
        args=[(l,A.d),(x,n),(y,n),(b,n),(p,A.B),(q,A.B)]
        ll,lx,ly,lb,lp,lq=given([LT(i,j) for i,j in args])
        hs=given([red(n,x,b),red(n,y,b),A.C(s,l,x,m,p),A.C(s,l,y,m,q)])
        e=law(A.rm1,n,x,x,b,A.positive,as_residue(n,x,lx),hs[0])
        f=law(A.rm1,n,y,b,y,A.positive,hs[1],as_residue(n,y,ly))
        cx=rw(trans(e,f),lambda z:A.C(s,l,z,m,p),hs[2])
        ls=hyp(LT(s,A.T.size))
        eq=A.csame(ls,ll,ly,at(D.gt,m),lp,lq,cx,hs[3])
        low=right(self.norm(mul(r,q),add(mul(r,q),self.cost(W.Z))),same_le(lift(eq,lambda i:mul(r,i))))
        proof=check(self.good(s,W.Z,n),intro_all(args,close([],hs,low)))
        self.init=close([s],[ls],proof)
        return self

    def advance(self):
        A,a=self.A,self.a
        l,x,y,b,p,q=vs(540,6)
        s,t,k,v,u,x1,y1,p0,p1,q0,q1=vs(546,11)
        n,m,r=A.n,A.m,A.r
        two=twice(W.O)
        ls,lt,pv,eq,old,move=given([LT(s,A.T.size),LT(t,A.T.size),LT(W.Z,v),EQ(n,mul(twice(v),u)),
                                       self.good(s,k,twice(v)),a.local(s,t,v)])
        args=[(l,A.d),(x,n),(y,n),(b,v),(p,A.B),(q,A.B)]
        ll,lx,ly,lb,lp,lq=given([LT(i,j) for i,j in args])
        hs=given([red(v,x,b),red(v,y,b),A.C(t,l,x,m,p),A.C(t,l,y,m,q)])
        def at_two(lx1,rx1,ly1,ry1,lp0,cp0,lp1,cp1,lq0,cq0,lq1,cq1):
            up=proj(law(move,l,ll,x,lx,x1,lx1,p1,lp1,p0,lp0,p,lp,rx1,cp1,cp0,hs[2]),0)
            down=proj(law(move,l,ll,y,ly,y1,ly1,q1,lq1,q0,lq0,q,lq,ry1,cq1,cq0,hs[3]),1)
            rot0=law(A.link,n,u,v,x,b,x1,pv,eq,hs[0],rx1)
            rot1=law(A.link,n,u,v,y,b,y1,pv,eq,hs[1],ry1)
            def option(rot,i,x,y):
                facts=split(hyp(D.data(rot)[i]))
                return list(zip(([x,y] if i==0 else [y,x]),(facts if i==0 else facts[::-1])))
            def branch(i,j):
                xs=option(rot0,i,(x,lx,p0,lp0,cp0),(x1,lx1,p1,lp1,cp1))
                ys=option(rot1,j,(y,ly,q0,lq0,cq0),(y1,ly1,q1,lq1,cq1))
                def compare(xx,yy):
                    (X,lX,P,lP,cP),a0=xx
                    (Y,lY,Q,lQ,cQ),a1=yy
                    low=proj(a0,0)
                    return law(old,l,ll,X,lX,Y,lY,D.data(low)[0],low,P,lP,Q,lQ,a0,a1,cP,cQ)
                bounds=[compare(xx,yy) for xx,yy in zip(xs,ys)]
                joined=self.derive(mul(two,mul(r,p)),mul(two,add(mul(r,q),self.cost(suc(k)))),up,*bounds,down)
                return cancel_times(at(D.zgt,W.O),joined)
            return cases(rot0,*[cases(rot1,branch(i,0),branch(i,1)) for i in [0,1]])
        def positions(lx1,rx1,ly1,ry1):
            def collect(todo,results):
                if not todo:return at_two(lx1,rx1,ly1,ry1,*results)
                (pos,w),*rest=todo
                return get(A.column(ls,ll,pos,at(D.gt,m)),w,lambda lw,c:collect(rest,results+[lw,c]))
            return collect([(lx,p0),(lx1,p1),(ly,q0),(ly1,q1)],[])
        out=get(law(A.rm,n,add(x,v),A.positive),x1,lambda lx1,rx1:
            get(law(A.rm,n,add(y,v),A.positive),y1,lambda ly1,ry1:positions(lx1,rx1,ly1,ry1)))
        body=check(self.good(t,suc(k),v),intro_all(args,close([],hs,out)))
        self.improve=close([s,t,k,v,u],[ls,lt,pv,eq,old,move],body)
        return self


    def clock(self):
        A,a=self.A,self.a
        n,m,r=A.n,A.m,A.r
        O,Z=W.O,W.Z
        k,j,v,u,h,s,e,t,h0=vs(562,9)
        def statement(k):
            return some([(v,suc(n)),(u,suc(n)),(h,n),(s,A.T.size)],
                 conj(LT(Z,v),EQ(n,mul(v,u)),self.log(v,h),EQ(add(k,h),j),self.good(s,k,v)))
        def claim(k):return IF(LE(k,j),statement(k))
        def unique(x,px,a,b,ta,tb):
            return get(law(self.total,x,px),V(578),lambda _,f:
                trans(law(proj(f,1),a,ta),flip(law(proj(f,1),b,tb))))
        def halve(lv,lu,pv,prod,log,big,fn):
            half=law(proj(self.dy,1),v,lv,u,lu,flip(prod),big)
            def part(le,eq):
                def positive(pe):
                    def small(lh0,record):
                        smaller=proj(record,0)
                        newer=rw(eq,lambda i:self.log(i,suc(h0)),proj(law(proj(self.rules,1),e,h0,smaller),0))
                        count=unique(v,pv,h,suc(h0),log,newer)
                        return fn(pe,eq,lh0,smaller,count)
                    return get(law(self.total,e,pe),h0,small)
                def fail(e0):
                    ev=combine(flip(pa(1,Z)),lift(e0,twice),eq)
                    return reject(H(flip(ev),pv),positive(hyp(LT(Z,e))).f)
                return caseZero(e,fail,positive)
            return get(half,e,part)
        lj=hyp(self.log(n,j))
        def base(l0,g):
            lj0=L(unique(n,A.positive,V(579),j,proj(g,0),lj),l0)
            def initial(ls,_):
                return put(statement(Z),[(n,at(D.gt,n)),(O,under(one_le(A.positive))),(j,lj0),(s,ls)],
                           pack(A.positive,flip(pa(10,n)),lj,eq0(j),law(self.init,s,ls)))
            return get(A.T.first(A.T.width),s,initial)
        first=intro(LE(Z,j),get(law(self.total,n,A.positive),V(579),base))
        step=hyp(LE(suc(k),j))
        lk=lt_le(at(D.gt,k),step)
        def old(lv,lu,lh,ls,pv,prod,log,progress,value):
            def big(bv):
                def half(pe,eq,lh0,smaller,count):
                    mid=trans(prod,lift(flip(eq),lambda i:mul(i,u)))
                    newer=trans(mid,self.norm(mul(twice(e),u),mul(e,twice(u))))
                    le=under(
                              le_le(right(eq,D.in_sum(e,e)),D.from_succ(v,n,lv)))
                    lu2=under(right(flip(newer),D.factor(pe,twice(u))))
                    progress0=combine(self.norm(add(suc(k),h0),add(k,suc(h0))),lift(flip(count),lambda i:add(k,i)),progress)
                    def next0(lt,move):
                        smooth=law(self.improve,s,t,k,e,u,ls,lt,pe,mid,rw(flip(eq),lambda z:self.good(s,k,z),value),move)
                        return put(statement(suc(k)),[(e,le),(twice(u),lu2),(h0,lt_le(lh0,D.from_succ(e,n,le))),(t,lt)],
                              pack(pe,newer,smaller,progress0,smooth))
                    return get(law(a.smooth,e,s,ls),t,next0)
                return halve(lv,lu,pv,prod,log,bv,half)
            def unit(eq):
                hzero=unique(O,pa(6),h,Z,rw(flip(eq),lambda i:self.log(i,h),log),proj(self.rules,0))
                eq0=combine(flip(pa(1,k)),lift(flip(hzero),lambda i:add(k,i)),progress)
                return reject(H(flip(eq0),lk),statement(suc(k)))
            return with_le(one_le(pv),big,unit)
        advance=intro(step.f,peel(use(hyp(claim(k)),weak_lt(lk)),[v,u,h,s],5,old))
        done=law(induction(k,claim(k),first,advance),j,pa(15,j))
        target=Bex(s,A.T.size,self.span(s,j))
        def final(lv,lu,lh,ls,pv,prod,log,progress,value):
            def big(bv):
                def half(pe,eq,lh0,smaller,count):
                    e0=cancel_left(trans(progress,flip(pa(1,j))),h,Z)
                    return reject(H(trans(flip(count),e0),at(D.zgt,h0)),target)
                return halve(lv,lu,pv,prod,log,bv,half)
            def unit(eq):
                ready=rw(flip(eq),lambda z:self.good(s,j,z),value)
                l,x,y,b,p,q=vs(540,6)
                args=[(l,A.d),(x,n),(y,n),(p,A.B),(q,A.B)]
                ll,lx,ly,lp,lq=given([LT(i,j0) for i,j0 in args])
                cp,cq=given([A.C(s,l,x,m,p),A.C(s,l,y,m,q)])
                bound=law(ready,l,ll,x,lx,y,ly,Z,pa(6),p,lp,q,lq,mod_one(x),mod_one(y),cp,cq)
                return give(target,s,ls,intro_all(args,close([],[cp,cq],bound)))
            return with_le(one_le(pv),big,unit)
        self.all=close([j],[lj],peel(done,[v,u,h,s],5,final))
        return self


def test():
    start('rounds')
    X=vs(400,4)
    T=Tape(X)
    n,d,m,r,V,w=terms=vs(404,6)
    T0=Tape(vs(410,4))
    Q,N=vs(414,2)
    U=Table(T,n,d,m,r,V,w).ready()
    a=Move(U,T0,Q,N)
    a.decode().move().aligned().combine().step()
    g=Rounds(a).initial().advance().clock()
    formula=close([],[g.total,g.rules,g.dy],g.all)
    finish(close([*X,*terms,*T0.pars,Q,N],[*T.assumptions,*U.conditions,*U.assumptions,*T0.assumptions,*a.budget,LT(W.Z,Q),a.pre()],formula))


if __name__=='__main__':test()

"""Derive the divisor criterion from least positive log witnesses."""
from xor_shift import *
from triple import split_digit


class Powers:
    def __init__(self,book):
        self.b=book
        self.norm=book.norm
        self.two=twice(W.O)
        self.pos=at(D.zgt,W.O)

    def parity(self,a,q,r,even,odd):
        """Pass a=2q to even, or a=2q+1 to odd."""
        def part(bound,lr,e):
            def zero(er):
                eq=trans(e,trans(lift(flip(er),lambda t:add(mul(self.two,q),t)),
                                 self.norm(add(mul(self.two,q),W.Z),twice(q))))
                return even(bound,eq)
            def one(pr):
                er=D.anti(D.from_succ(r,W.O,lr),one_le(pr))
                return odd(trans(e,lift(er,lambda t:add(mul(self.two,q),t))))
            return caseZero(r,zero,one)
        return wrap_ex(at(use(at(D.div,self.two),self.pos),a),[q,r],part)

    def twice_dy(self):
        r,q,u,z,v=vs(7240,5)
        a,b,k=vs(240,3)
        lower=hyp(dy(r))
        pr,even=split(lower)
        n=twice(r)
        goal=Bex(k,suc(a),EQ(twice(k),a))
        e,gt=given([EQ(mul(a,b),n),LT(W.O,a)])
        def odd(ea):
            def reduced(_,eb):
                raw=combine(self.norm(mul(self.two,mul(a,z)),mul(a,twice(z))),
                            lift(flip(eb),lambda t:mul(a,t)),e,self.norm(n,mul(self.two,r)))
                small=halve_eq(raw)
                pa0,pz=pos_product(pr,small)
                la=D.bounded_succ(right(trans(pa(12,z,a),small),D.factor(pz,a)))
                lz=D.bounded_succ(right(small,D.factor(pa0,z)))
                return apply(many(even,(a,la),(z,lz)),small,gt)
            def impossible(eb):
                # (2q+1)(2z+1) = 2(2qz+q+z)+1 cannot equal 2r.
                t=add(add(twice(mul(q,z)),q),z)
                lhs=suc(mul(self.two,t))
                rhs=add(mul(self.two,r),W.Z)
                eq=combine(self.norm(lhs,mul(suc(mul(self.two,q)),suc(mul(self.two,z)))),
                           lift(flip(ea),lambda y:mul(y,suc(mul(self.two,z)))),
                           lift(flip(eb),lambda y:mul(a,y)),e,self.norm(n,rhs))
                _,bad=split_digit(self.pos,t,r,W.O,W.Z,next_gt(W.O),self.pos,eq)
                return absurd(H(bad,pa(6)),pa(15,W.Z),goal)
            return self.parity(b,z,v,reduced,impossible)
        known=self.parity(a,q,u,lambda l,eq:give(goal,q,l,flip(eq)),odd)
        rule=intro_all([(a,suc(n)),(b,suc(n))],intros([e.f,gt.f],known))
        return close([r],[lower],check(dy(n),pair(twice_pos(pr),rule)))

    def unit(self):
        a,b,k=vs(240,3)
        gt=hyp(LT(W.O,a))
        small=D.from_succ(a,W.O,hyp(LT(a,self.two)))
        goal=Bex(k,suc(a),EQ(twice(k),a))
        nope=absurd(gt,small,goal)
        rule=intro_all([(a,self.two),(b,self.two)],intros([EQ(mul(a,b),W.O),gt.f],nope))
        return check(dy(W.O),pair(pa(6),rule))

    def least(self):
        w,X,i,s,r=vs(7245,5)
        def stages(t):return Ball(s,suc(X),IF(self.b.place(t,s),dy(s)))
        data=hyp(self.b.place(W.Z,s))
        positive=parts(data,[0,0])
        def smaller(lt):
            no=inst(proj(data,1),W.O,lt)
            return absurd(pair(pa(6),self.b.unit),no,dy(s))
        first=with_le(one_le(positive),smaller,lambda e:rw(e,dy,self.unit()))
        base=intro_all([(s,suc(X))],intro(data.f,first))
        now=hyp(self.b.place(suc(i),s))
        step=self.twice_dy()
        def previous(lr,proof):
            pl,e=split(proof)
            old=inst(hyp(stages(i)),r,lt_trans(lr,hyp(LT(s,suc(X)))))
            return rw(flip(e),dy,law(step,r,use(old,pl)))
        move=get(law(self.b.prev,i,s,now),r,previous)
        advance=intro_all([(s,suc(X))],intro(now.f,move))
        all0=induction(i,stages(i),base,advance)
        return gens([w,X],inst(at(all0,w),X,next_gt(X)))

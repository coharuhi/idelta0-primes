"""Short reader on the same quadratic seed grid as the long tests.
Stage i reads only the stored bits numbered strictly below i.
"""
from seed_action import *


def toggle(f,g):
    return iff(f,-g)


def toggle_known(f,g,p):
    return known_left(f,-g,p)


def constant(false):
    """Given not P, simplify P & Q to false for any Q."""
    def drop(q):
        both=AND(-false.f,q)
        return prove_by_contra(both,proj(hyp(both),0),false)
    return drop


class Samples:
    def __init__(self,s):
        self.s=s
        self.T=s.T0
        self.Y,self.rule=vs(7350,2)
        self.top=hyp(s.b.place(self.T,self.Y))
        self.S=s.bits.separate(self.Y,self.T,self.top)
        self.pY=parts(self.top,[0,0])
        self.L=s.L
        self.M=mul(self.L,self.Y)
        self.P=s.P
        self.stride=mul(s.d,sq(s.w))
        self.width=hyp(EQ(mul(self.stride,s.w),self.T))

    def beta(self,i,u):return R(add(self.rule,i),u)
    def slot(self,t,v):return add(mul(self.stride,t),v)
    def bit(self,y,a):return self.s.bits.bit(self.Y,y,a)
    def chosen(self,i,u,a):return AND(LT(a,i),self.beta(a,u))
    def base(self,i,y,u,a):return toggle(self.bit(y,a),self.chosen(i,u,a))

    def cell(self,i,y,u,a,kind):
        raw=self.base(i,y,u,a)
        if kind=='next':return toggle(EQ(a,i),raw)
        if kind=='last':return toggle(EQ(suc(a),i),raw)
        assert kind=='plain'
        return raw

    def grid(self,i,y,kind):
        return grid(self.s,lambda u,t,v:self.cell(i,y,u,self.slot(t,v),kind))

    def test(self,i,f,y,u,kind):
        return self.grid(i,y,kind).direct_test(f,u,False)

    def transfer(self,i,y,kind,j,z,other,f,u,calculation):
        left,right=self.grid(i,y,kind),self.grid(j,z,other)
        step=lift_rows(left,u,right,u,calculation)
        return lift_test(left,u,right,u,f,False,step)

    def step_bit(self,i,y,u,a,opposite,positive,value):
        """Apply the i-th bit, optionally toggling it once more."""
        inc=LT(a,suc(i))
        b=self.beta(a,u)
        bit=self.bit(y,a)
        later=self.base(suc(i),y,u,a)
        earlier=self.base(i,y,u,a)
        change=positive!=opposite
        def choice(yes):
            same=yes.f==EQ(a,i)
            if same:
                up=rw(flip(yes),lambda k:LT(k,suc(i)),next_gt(i))
                down=rw(flip(yes),lambda k:LE(i,k),pa(15,i))
                before=constant(down)(b)
                yes_b=rw(flip(yes),lambda k:self.beta(k,u) if positive else -self.beta(k,u),value)
                if positive:after=pair(up,yes_b)
                else:
                    q=AND(inc,b)
                    after=prove_by_contra(q,proj(hyp(q),1),yes_b)
                # bit XOR chosen, with the truth value of chosen known.
                def simplify(index,flag):
                    f=self.chosen(index,u,a)
                    swapped=pair(intro(toggle(bit,f),reverse(hyp(toggle(bit,f)))),
                                 intro(iff(-f,bit),reverse(hyp(iff(-f,bit)))))
                    return together(swapped,known_left(-f,bit,flag))
                p=simplify(suc(i),after)
                q=simplify(i,before)
                head=lift(yes,suc)
            else:
                lo=LT(a,i)
                high=use(at(D.last,a,i),hyp(inc))
                smaller=cases(high,hyp(lo),absurd(hyp(-yes.f),yes,lo))
                first=pair(intro(inc,smaller),intro(lo,lt_trans(hyp(lo),next_gt(i))))
                def way(src,dst,le):
                    chosen=AND(src,b)
                    x,v=split(hyp(chosen))
                    return intro(chosen,pair(use(le,x),v))
                chosen=pair(way(inc,lo,proj(first,0)),way(lo,inc,proj(first,1)))
                p=rearrange(reflect(bit),negated(chosen))
                q=reflect(earlier)
                lifted=EQ(suc(a),suc(i))
                eq=cancel_left(combine(pa(3,W.O,a),hyp(lifted),pa(3,i,W.O)),a,i)
                head=prove_by_contra(lifted,eq,yes)
            def adjusted(expr,raw,sign,do):
                if not do:return raw
                out=toggle_known(abs(sign.f),expr,sign)
                return together(out,negated(raw) if same else raw)
            p=adjusted(later,p,head,opposite)
            q=adjusted(earlier,q,yes,change)
            return together(p,reverse(q))
        return decide(EQ(a,i),choice,choice)

    def step_at(self,i,y,f,u):
        def branch(positive,value):
            def move(opp):
                target='next' if positive!=opp else 'plain'
                def row(B,t,lt):
                    a=self.slot(t,evaluate(B,t))
                    return self.step_bit(i,y,u,a,opp,positive,value)
                return self.transfer(suc(i),y,'last' if opp else 'plain',i,y,target,f,u,row)
            return intro(value.f,pair(move(False),move(True)))
        flag=self.beta(i,u)
        return pair(branch(True,hyp(flag)),branch(False,hyp(-flag)))

    def step(self):
        i,y,f,u=vs(7352,4)
        return gens([i,y,f,u],self.step_at(i,y,f,u))

    def key(self,y,f):return add(mul(self.L,y),f)

    def ask(self,i,h,u,post,second):
        z,r=vs(7356,2)
        kind='next' if second!=post else 'plain'
        hit=self.test(i,r,z,u,kind)
        return some([(z,self.Y),(r,self.L)],AND(EQ(self.key(z,r),h),hit))

    def correct(self,i,h,u,post,second):
        query=self.ask(i,h,u,post,second)
        return iff(query if second else -query,self.beta(i,u))

    def decode(self,i,y,f,u,post,second,lf):
        z,r=vs(7356,2)
        kind='next' if second!=post else 'plain'
        test=self.test(i,f,y,u,kind)
        h=self.key(y,f)
        ask=self.ask(i,h,u,post,second)
        def one(lz,lr,data):
            eq,hit=split(data)
            ey,ef=split_digit(self.posL,z,y,r,f,lr,lf,eq)
            result=rw(ey,lambda t:self.test(i,r,t,u,kind),hit)
            return rw(ef,lambda t:self.test(i,t,y,u,kind),result)
        forward=wrap_ex(hyp(ask),[z,r],one)
        back=put(ask,[(y,hyp(LT(y,self.Y))),(f,lf)],pair(refl(h),hyp(test)))
        return pair(intro(ask,forward),intro(test,back))

    def compare(self,i,y,f,u,post):
        h=self.key(y,f)
        def signal(other):return self.test(suc(i),f,y,u,'last' if other else 'plain')
        return address_pair(signal(post),-signal(not post),
                            self.correct(i,h,u,post,False),self.correct(i,h,u,post,True))

    def both(self,i,y,f,u,lf):
        decoded={(p,q):self.decode(i,y,f,u,p,q,lf) for p in (False,True) for q in (False,True)}
        rules=split(self.step_at(i,y,f,u))
        flag=self.beta(i,u)
        def given_value(positive,truth):
            moves=split(use(rules[0 if positive else 1],truth))
            def side(post):
                def to_query(second):
                    changed=second!=positive
                    move=moves[int(post!=changed)]
                    return together(move,reverse(decoded[post,second]))
                live=proj(to_query(positive),0)
                miss=proj(negated(to_query(not positive)),0)
                src,opposite=-W.expr[live.f][1],-W.expr[miss.f][1]
                accept=use(live,hyp(src))
                reject=use(miss,hyp(opposite))
                if positive:
                    left=both_true(accept,truth)
                    right=both_true(reject,truth)
                else:
                    left=both_false(accept,truth)
                    right=both_false(reject,truth)
                proof=pair(intro(src,left),intro(opposite,right))
                goal=self.compare(i,y,f,u,post)
                _,a,b=W.expr[goal]
                return check(goal,ors(proof,a if positive else b,not positive))
            return pair(side(False),side(True))
        return decide(flag,lambda t:given_value(True,t),lambda t:given_value(False,t))

    def select(self,positive):
        for _ in range(4):positive=product(positive,positive)
        self.posL=positive
        i,y,f,u=vs(7352,4)
        ly,lf=given([LT(y,self.Y),LT(f,self.L)])
        bound=within(self.posL,ly,lf)
        across=intro_all([(u,self.P)],self.both(i,y,f,u,lf))
        return close([i,y,f],[ly,lf],pair(bound,across))

    def at_slot(self,B,t,lt):
        s=self.s
        lo=[hyp(LT(b,s.d)) for b in B]
        width=law(s.width,*B,t,*lo,lt)
        positive=product(s.pd,product(s.pw,s.pw))
        return H(self.width,within(positive,lt,width))

    def tail(self,i,y,z):
        a=V(7360)
        return Ball(a,self.T,IF(LE(i,a),iff(self.bit(y,a),self.bit(z,a))))

    def initial(self):
        y,z=vs(7361,2)
        j=V(7088)
        ly,lz,old=given([LT(y,self.Y),LT(z,self.Y),self.tail(W.Z,y,z)])
        two=use(inst(old,j,hyp(LT(j,self.T))),pa(5,j))
        eq=use(many(self.S,(y,ly),(z,lz)),intro_all([(j,self.T)],two))
        return close([y,z],[ly,lz,old],eq)

    def toggle_input(self,i,y):
        """A single flipped shift code works at every sample index."""
        s=self.s
        def target(a):return toggle(EQ(a,i),self.bit(y,a))
        return s.encode(self.Y,self.T,self.top,self.S,target,*vs(7363,4))

    def toggle_hits(self,i,y,z,f,u,flipped):
        """Replace an actual toggle in the test by the flipped shift code."""
        def step(B,t,lt):
            a=self.slot(t,evaluate(B,t))
            shift=inst(flipped,a,self.at_slot(B,t,lt))
            here=EQ(a,i)
            bit=self.bit(y,a)
            b=self.chosen(i,u,a)
            def side(case):
                digit=together(shift,toggle_known(here,bit,case))
                left=rearrange(digit,reflect(-b))
                right=toggle_known(here,self.base(i,y,u,a),case)
                if case.f==here:
                    # Flipping either side of an equivalence flips its value.
                    def decide_bit(p):
                        src=known_left(-bit,-b,p)
                        dst=negated(known_left(bit,-b,p))
                        return together(src,reverse(dst))
                    change=decide(bit,decide_bit,decide_bit)
                    left=together(left,change)
                return together(left,reverse(right))
            return decide(here,side,side)
        return self.transfer(i,z,'plain',i,y,'next',f,u,step)

    def next_bit(self,i,y,z,li,flipped):
        return together(inst(flipped,i,li),toggle_known(EQ(i,i),self.bit(y,i),refl(i)))

    def past(self,i,y,z,t,lt,gt,flipped):
        eq=EQ(t,i)
        ne=prove_by_contra(eq,H(hyp(eq),gt),pa(15,i))
        return together(inst(flipped,t,lt),toggle_known(eq,self.bit(y,t),ne))

    def tail_move(self,i,y,z,at_position,beyond):
        t=V(7360)
        lt=hyp(LT(t,self.T))
        ge=hyp(LE(i,t))
        def same(e):
            return rw(e,lambda a:iff(self.bit(y,a),self.bit(z,a)),at_position)
        result=with_le(ge,lambda gt:beyond(t,lt,gt),same)
        return check(self.tail(i,y,z),intro_all([(t,self.T)],intro(ge.f,result)))

    def route(self,i,y,z,f,u):
        """Get the ordered samples on both sides of the comparison."""
        def one(a,b):
            return self.test(suc(i),f,a,u,'last' if b else 'plain')
        def before(a):return self.test(i,f,a,u,'plain')
        def match(v,c,d):
            plus=address_pair(one(y,False),one(y,True),before(y),before(v))
            minus=address_pair(before(c),before(d),one(z,False),one(z,True))
            return AND(plus,minus)
        return match

    def pair_inputs(self):
        i,y,z,v,w,c,d,f,u=vs(7367,9)
        li,ly,lz,old=given([LT(i,self.T),LT(y,self.Y),LT(z,self.Y),self.tail(suc(i),y,z)])
        matched=self.route(i,y,z,f,u)
        def output(v,c,d):
            point=every([(f,self.L),(u,self.P)],matched(v,c,d))
            return conj(self.tail(i,y,c),self.tail(i,v,d),point)
        target=some([(v,self.Y),(c,self.Y),(d,self.Y)],output(v,c,d))
        step=self.step()
        def unpack_y(lv,data):
            ey=proj(data,0)
            a=self.next_bit(i,y,v,li,ey)
            yes=self.toggle_hits(i,y,v,f,u,ey)
            def unpack_z(lw,data):
                ez=proj(data,0)
                b=self.next_bit(i,z,w,li,ez)
                other=self.toggle_hits(i,z,w,f,u,ez)
                def keep(t,lt,gt):
                    return use(inst(old,t,lt),D.discard(i,t,gt))
                def both(agree,swapped):
                    entry,exit=(w,z) if swapped else (z,w)
                    if swapped:
                        left=together(agree,reverse(b))
                        right=together(a,negated(agree))
                    else:
                        left=agree
                        right=together(together(a,negated(agree)),reverse(b))
                    def shifted(t,lt,gt):
                        return self.past(i,z,w,t,lt,gt,ez)
                    def first(t,lt,gt):
                        move=keep(t,lt,gt)
                        return together(move,reverse(shifted(t,lt,gt))) if swapped else move
                    def second(t,lt,gt):
                        move=together(self.past(i,y,v,t,lt,gt,ey),keep(t,lt,gt))
                        return move if swapped else together(move,reverse(shifted(t,lt,gt)))
                    row=self.tail_move(i,y,entry,left,first)
                    row2=self.tail_move(i,v,exit,right,second)
                    def choose(truth,positive):
                        def moves(a,change):
                            side=proj(at(step,i,a,f,u),int(not positive))
                            low,high=split(use(side,truth))
                            if positive:low=together(low,reverse(change))
                            else:high=together(high,reverse(change))
                            return low,high
                        a0,a1=moves(y,yes)
                        b0,b1=moves(z,other)
                        lhs=pair(proj(a0,0),proj(a1,0))
                        crossed=positive!=swapped
                        p,q=(b1,b0) if crossed else (b0,b1)
                        rhs=pair(proj(p,1),proj(q,1))
                        first,second=W.expr[-matched(v,entry,exit)][1:]
                        def order(p,field,rev):
                            _,x0,x1=W.expr[-field]
                            return check(-field,ors(p,x0 if rev else x1,not rev))
                        return pair(order(lhs,first,positive),order(rhs,second,crossed))
                    point=decide(self.beta(i,u),lambda hit:choose(hit,True),lambda miss:choose(miss,False))
                    across=intro_all([(f,self.L),(u,self.P)],point)
                    chosen=[(v,lv),(w,lw),(z,lz)] if swapped else [(v,lv),(z,lz),(w,lw)]
                    return put(target,chosen,pack(row,row2,across))
                g,h=self.bit(y,i),self.bit(z,i)
                def different(no):
                    left=prove_by_contra(h,both_true(hyp(g),hyp(h)),no)
                    right=prove_by_contra(-g,both_false(hyp(-g),hyp(-h)),no)
                    return both(pair(intro(g,left),intro(-h,right)),True)
                return decide(iff(g,h),lambda p:both(p,False),different)
            return get(self.toggle_input(i,z),w,unpack_z)
        result=get(self.toggle_input(i,y),v,unpack_y)
        return close([i,y,z],[li,ly,lz,old],result)

def prove(directory,path):
    setup(path)
    W.subst_lemma=cache(W.subst_lemma)
    P.init()
    s=SliceTests(Path(directory))
    obj=Samples(s)
    pos=hyp(LT(W.Z,s.h))
    args=[s.h,s.X,s.w,s.d,s.rule,s.testbase,obj.Y,obj.rule,obj.T]
    guard=[pos,s.pw,s.pd,obj.top,obj.width]
    finish(close(args,guard,pack(obj.initial(),obj.pair_inputs(),obj.select(pos))))


if __name__=='__main__':prove(*sys.argv[1:])

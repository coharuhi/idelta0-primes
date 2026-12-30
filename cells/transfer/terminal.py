"""Remove the matching labels on the final q masks. A last-stage hit
only needs enough distinct quotient labels for its own digit.
"""
from ordered import OrderedMerge
from last_digit import LastDigit
from tail_shift import TailTransfer
from threshold import test
from labels import fresh
from dyadic import Powers
from reward import difference
from slices import *


class Terminal(OrderedMerge):
    def prepare_windows(self):
        super().prepare_windows()
        w=self.windows
        last=self.last_digit=LastDigit(w,self.q,self.bits,self.q_small)
        self.read_final=last.lemma()
        self.bits.use_binary()
        self.by_tail=TailTransfer(self.C,self.bits,self.tests,self.L).bound()
        self.q_power=law(Powers(self.sample.b).least(),last.r,self.q,last.top)
        for key in ('by_tail','q_power','bits'):
            setattr(self.rows0,key,getattr(self,key))
        stats('low digit and analytic bound for an XOR image in a final segment')

    def guards(self):return [*super().guards(),self.last_digit.top]

    def final_condition(self,k):
        u,m,a,d=vs(7529,4)
        src=self.address(k,u)
        pair0=self.bits.xor(self.q,m,a,d)
        hits=chain(pair0,probe(self.C,src,a),test(self.K,self.A,d))
        law=every([(a,self.q),(d,self.q)],hits)
        return hyp(Ball(u,self.P,Bex(m,self.q,law)))

    def final_word(self,k,u,lu,all_words):
        C,q=self.C,self.q
        m,x,a,d,z=V(7530),V(4876),V(7226),V(7227),V(7533)
        src=self.address(k,u)
        X=self.tests(src).given(q,x)
        def witness(_,trials):
            def gap(h,e):
                # K=A+h. Every successful d satisfies h^2 <= d.
                la,ld=given([LT(a,q),LT(d,q)])
                hit=hyp(probe(self.C,src,a))
                match=hyp(self.bits.xor(q,m,a,d))
                ok=apply(many(trials,(a,la),(d,ld)),match,hit)
                def choose(_,data):
                    small,large=split(data)
                    le=C.derive(h,z,large,same_le(e))
                    return le_le(mul_le(le,le),small)
                le=get(ok,z,choose)
                all0=intro_all([(a,q),(d,q)],intros([match.f,hit.f],le))
                bound=right(e,right(pa(3,h,self.A),D.in_sum(h,self.A)))
                compare=law(self.by_tail,q,m,src,sq(h),self.q_small,self.q_power,
                            mul_le(bound,bound),all0)
                many_hits=take(compare,X)
                quarter=C.derive(self.K,four0(h),self.ratio,*([same_le(flip(e))]*4))
                return C.derive(add(sixteen(x),q),sixteen(q),
                                P.scale(sixteen(W.O),many_hits),mul_le(quarter,quarter))
            return difference(self.range_bound(),V(7534),gap)
        return claim([X],get(inst(all_words,u,lu),m,witness))

    def support(self,d):
        r,l,v,s=vs(4864,4)
        slots=Ball(s,l,fresh(v,self.A,s))
        body=conj(LE(sq(r),d),LE(self.K,add(l,r)),slots)
        return some([(r,self.K),(l,suc(self.K)),(v,self.C.X)],body)

    def at_end(self):
        y,d=vs(7535,2)
        w=self.windows
        inputs=[self.last_digit.digit(self.J,y,d),w.stage(self.J,y)]
        return hyp(every([(y,self.sample.X),(d,self.q)],chain(*inputs,self.support(d))))

    def hit_digit(self,y,ly,d,ld,digit,hit):
        good=apply(many(self.at_end(),(y,ly),(d,ld)),digit,hit)
        return self.terminal_test(good,d)

    def final_trials(self):
        u,m,a,d=vs(7529,4)
        x,y,z=vs(7537,3)
        s,w=self.sample,self.windows
        lu,la,ld=given([LT(u,self.P),LT(a,self.q),LT(d,self.q)])
        j=self.J
        mask=self.bits.xor(self.q,m,a,d)
        src=self.address(self.slot(j,self.w),u)
        row=probe(self.C,src,a)
        rule=every([(a,self.q),(d,self.q)],chain(mask,row,test(self.K,self.A,d)))
        goal=Bex(m,self.q,rule)
        fit=le_le(D.plus_l(mul(j,w.pitch),self.last_digit.low),self.headroom)
        pre,table=self.expose(j,self.w,a,False,next_gt(j),next_gt(self.w),lt_le(la,self.q_small))
        seen=use(proj(inst(table,u,lu),0),hyp(row))
        v=self.stages.grid(self.T0,W.Z,'plain')
        word=s.encode(s.X,s.h,s.topX,self.separator,lambda t:v.direct(t,u),*vs(7540,4))
        def ready(lx,proof):
            move=law(self.read_final,j,x,fit)
            def got(lm,action):
                map0=use(many(action,(a,la),(d,ld)),hyp(mask))
                def witness(lz,data):
                    generated,hit=split(data)
                    eq=self.same_sample(z,lz,x,lx,generated,proj(proof,0))
                    f=self.test_key(self.slot(j,self.w),a)
                    tested=rw(eq,lambda v:s.accepts(f,v),hit)
                    ask=use(proj(inst(pre,x,lx),0),tested)
                    def accept(ly,info):
                        placed,yes=split(info)
                        digit=use(inst(map0,y,ly),placed)
                        return self.hit_digit(y,ly,d,ld,digit,yes)
                    return get(ask,y,accept)
                trial=get(seen,z,witness)
                all0=intro_all([(a,self.q),(d,self.q)],intros([mask,row],trial))
                return give(goal,m,lm,all0)
            return get(move,m,got)
        return intro_all([(u,self.P)],get(word,x,ready))

    def criteria(self):
        facts=super().criteria()
        facts.remove(self.rows0.assumptions()[4])
        return [*facts,self.at_end()]

    def complete(self,proof):
        proof=super().complete(proof)
        link=check(self.rows0.assumptions()[4].f,self.final_trials())
        stats('final mask count from the last digit and distinct quotient labels')
        return cut(link,proof)


def prove(C):
    t=Terminal(C)
    return close(t.all_args(),t.guards(),pack(*t.shown(),t.conflict()))


if __name__=='__main__':export(prove,*sys.argv[1:])

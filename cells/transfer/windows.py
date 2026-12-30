"""Mask prefixes for adjacent moving-digit tests in a common window.
A zero mask bit leaves the test unchanged. A set bit flips one position.
"""
from row_shift import *


class Windows:
    def __init__(self,s,n):
        self.s,self.n=s,n
        self.pitch,self.base=vs(7430,2)

    def at(self,j,t):return add(mul(j,self.pitch),t)

    def selected(self,a,t):return self.s.bits.bit(self.n,a,t)

    def active(self,j,t,a,d):
        b=V(7432)
        return Bex(b,t,AND(EQ(self.at(j,b),d),self.selected(a,b)))

    def placed(self,j,t,a,z,y):
        d=V(7433)
        s=self.s
        digit=toggle(self.active(j,t,a,d),s.bits.bit(s.X,z,d))
        return Ball(d,s.h,iff(s.bits.bit(s.X,y,d),digit))

    def stage(self,k,y):return R(add(self.base,k),y)

    def ask(self,j,k,t,a,z):
        y=V(7434)
        return Bex(y,self.s.X,AND(self.placed(j,t,a,z,y),self.stage(k,y)))

    def unchanged(self,j,t,a,d,no):
        """The new location cannot contribute if its bit is off or its
        address differs from d."""
        b=V(7435)
        old=self.active(j,t,a,d)
        new=self.active(j,suc(t),a,d)
        def remove(lb,hit):
            def earlier(lt):return give(old,b,lt,hit)
            def last(eq):
                end=rw(eq,lambda u:AND(EQ(self.at(j,u),d),self.selected(a,u)),hit)
                return absurd(end,no,old)
            return with_le(D.from_succ(b,t,lb),earlier,last)
        def extend(lb,hit):return give(new,b,lt_trans(lb,next_gt(t)),hit)
        return pair(intro(old,get(hyp(old),b,extend)),intro(new,get(hyp(new),b,remove)))

    def previous(self,j,t,a):
        i=self.at(j,t)
        b=V(7435)
        old=self.active(j,t,a,i)
        def hit(lb,data):
            same=cancel_left(proj(data,0),b,t)
            return absurd(H(flip(same),lb),pa(15,b),LT(W.Z,W.Z))
        bad=get(hyp(old),b,hit)
        return prove_by_contra(old,bad,pa(15,W.Z))

    def compare_bits(self,j,t,a,z,v,d,ld,flag,inputs):
        s=self.s
        i=self.at(j,t)
        bit=self.selected(a,t)
        old=self.active(j,t,a,d)
        new=self.active(j,suc(t),a,d)
        def entry(x):return s.bits.bit(s.X,x,d)
        if flag.f==-bit:
            end=AND(EQ(i,d),bit)
            never=prove_by_contra(end,proj(hyp(end),1),flag)
            return rearrange(self.unchanged(j,t,a,d,never),reflect(-entry(z)))
        at_d=inst(inputs,d,ld)
        def away(ne):
            test=AND(EQ(i,d),bit)
            off=prove_by_contra(test,proj(hyp(test),0),ne)
            eq=together(at_d,selected(EQ(i,d),-entry(z),entry(z),ne))
            return rearrange(self.unchanged(j,t,a,d,off),negated(reverse(eq)))
        def here(e):
            low=rw(e,lambda u:-self.active(j,t,a,u),self.previous(j,t,a))
            high=give(new,t,next_gt(t),pair(e,flag))
            left=toggle_known(old,entry(z),low)
            right=toggle_known(new,entry(v),high)
            flipped=together(at_d,selected(EQ(i,d),-entry(z),entry(z),e))
            return together(together(left,reverse(negated(flipped))),reverse(right))
        return decide(EQ(i,d),here,away)

    def transfer(self,j,k,t,a,z,v,flag,inputs):
        """Use the same tested word before and after the step."""
        s=self.s
        y,d=V(7434),V(7433)
        old=self.ask(j,k,t,a,z)
        new=self.ask(j,k,suc(t),a,v)
        move=self.compare_bits(j,t,a,z,v,d,hyp(LT(d,s.h)),flag,inputs)
        def way(source,dest,proof):
            def got(ly,info):
                word,hit=split(info)
                each=inst(word,d,hyp(LT(d,s.h)))
                match=intro_all([(d,s.h)],together(each,proof))
                return give(dest,y,ly,pair(match,hit))
            return intro(source,get(hyp(source),y,got))
        return pair(way(old,new,move),way(new,old,reverse(move)))

    def zero(self):
        j,k,a,z,y=vs(7436,5)
        s=self.s
        start=self.ask(j,k,W.Z,a,z)
        at_z=self.stage(k,z)
        def no(d):
            active=self.active(j,W.Z,a,d)
            b=V(7442)
            bad=get(hyp(active),b,lambda lb,_:absurd(lb,pa(5,b),LT(W.Z,W.Z)))
            return prove_by_contra(active,bad,pa(15,W.Z))
        def off(d):
            return toggle_known(self.active(j,W.Z,a,d),s.bits.bit(s.X,z,d),no(d))
        bits=V(7433)
        lz=hyp(LT(z,s.X))
        proof=pair(intro_all([(bits,s.h)],reverse(off(bits))),hyp(at_z))
        direct=give(start,z,lz,proof)
        separate=s.bits.separate(s.X,s.h,s.topX)
        def from_test(ly,info):
            word,test=split(info)
            h=V(7088)
            same=together(inst(word,h,hyp(LT(h,s.h))),off(h))
            eq=use(many(separate,(y,ly),(z,lz)),intro_all([(h,s.h)],same))
            return rw(eq,lambda x:self.stage(k,x),test)
        return close([j,k,a,z],[lz],pair(intro(start,get(hyp(start),y,from_test)),intro(at_z,direct)))

    def lemma(self,model):
        s=self.s
        j,k,t,a,z,v=vs(7443,6)
        bit=self.selected(a,t)
        plain=self.transfer(j,k,t,a,z,z,hyp(-bit),None)
        input0=hyp(model.toggle_word(self.at(j,t),z,v))
        changed=self.transfer(j,k,t,a,z,v,hyp(bit),input0)
        return gens([j,k,t,a,z],pair(intro(-bit,plain),intro(bit,gen(v,intro(input0.f,changed)))))

def prove(directory,path):
    setup(path)
    W.subst_lemma=cache(W.subst_lemma)
    P.init()
    s=Stored(Path(directory))
    n=V(7449)
    windows=Windows(s,n)
    args=[s.h,s.X,n,windows.pitch,windows.base]
    theorem=pair(windows.zero(),windows.lemma(Embedding(s)))
    finish(close(args,[s.topX],theorem))


if __name__=='__main__':prove(*sys.argv[1:])

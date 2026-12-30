"""Both edit formats give least positive representatives in the common vector."""
from competitors import *


class Words(Competitors):
    def aligned(self,a,z,same,j,lj,i,li):
        bits=many(same,(j,lj),(i,li))
        def direction(u,rule):
            bit=self.digit(u,j,i)
            return intro(bit,proj(use(rule,pair(lj,hyp(bit))),1))
        return pair(direction(a,proj(bits,0)),direction(z,proj(bits,1)))

    def position(self,a,z,same,t,lt):
        j,i=vs(3196,2)
        def got(_,li,eq):
            low,_=D.under(self.v,t,self.pv,j,i,li,eq)
            big=hyp(LE(self.c,j))
            lj=prove_by_contra(big.f,lt,le_le(D.times_l(self.pv,big),low))
            def pair_at(s):
                return iff(self.bits.bit(self.U,a,s),self.bits.bit(self.U,z,s))
            return rw(flip(eq),pair_at,self.aligned(a,z,same,j,lj,i,li))
        return wrap_ex(at(use(at(D.div,self.v),self.pv),t),[j,i],got)

    def transfer_least(self,a,positive,fn):
        z=V(3198)
        bad=-proj(hyp(self.canonical(a)),1).f
        def smaller(lz,data):
            pos,same=split(data)
            return fn(z,lz,pos,same)
        impossible=get(hyp(bad),z,smaller)
        least=prove_by_contra(bad,impossible,pa(15,W.Z))
        return check(self.canonical(a),pair(positive,least))

    def brief(self,a,m,b,pb,room,code):
        def fail(z,lz,pos,same):
            t,i=vs(3015,2)
            lt,li=given([LT(t,suc(m)),LT(i,b)])
            small=lt_le(within(pb,lt,li),room)
            both=self.position(a,z,same,add(mul(b,t),i),small)
            all_bits=intro_all([(t,suc(m)),(i,b)],both)
            least=proj(code,1)
            bad=give(-least.f,z,lz,pair(pos,all_bits))
            return absurd(bad,least,LT(W.Z,W.Z))
        return self.transfer_least(a,proj(code,0),fail)

    def packed_word(self,a,code):
        def fail(z,lz,pos,same):
            j,i=vs(3002,2)
            lj,li=given([LT(j,self.c),LT(i,self.v)])
            bits=self.aligned(a,z,same,j,lj,i,li)
            cell=many(parts(code,[0,1]),(j,lj),(i,li))
            hit=together(reverse(bits),cell)
            table=intro_all([(j,self.c),(i,self.v)],hit)
            least=proj(code,1)
            bad=give(-least.f,z,lz,pair(pos,table))
            return absurd(bad,least,LT(W.Z,W.Z))
        return self.transfer_least(a,parts(code,[0,0]),fail)


def prove(directory,path):
    setup(path)
    W.subst_lemma=cache(W.subst_lemma)
    P.init()
    b=Book(Path(directory)/'capacity.lk')
    args=vs(3053,5)
    vec=Words(b,Radix(b,0),*args)
    m,w,a=vs(3199,3)
    pb,room,code=given([LT(W.Z,w),LE(mul(w,suc(m)),mul(vec.v,vec.c)),
                        canonical(vec.bits,vec.U,m,w,a)])
    brief=close([m,w],[pb,room,code],vec.brief(a,m,w,pb,room,code))
    q=V(3008)
    def good(z):return AND(LT(W.Z,z),vec.packed(R,z))
    packed=hyp(AND(good(a),-Bex(q,a,good(q))))
    long=intro(packed.f,vec.packed_word(a,packed))
    finish(close([vec.c,vec.v,vec.U,a],[vec.pv],pair(brief,long)))


if __name__=='__main__':prove(*sys.argv[1:])

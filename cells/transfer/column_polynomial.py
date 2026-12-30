"""Interpolate canonical columns using zero-extended coefficient vectors."""
from root_cover import *
from canonical_edit import canonical,agree


def canonical_equal(bits,U,m,v,a,w,ca,cw,same):
    """Both codes are the least positive representatives of the same bits."""
    t,i=vs(3015,2)
    lt,li=given([LT(t,suc(m)),LT(i,v)])
    other=intro_all([(t,suc(m)),(i,v)],reverse(many(same,(t,lt),(i,li))))
    def rule(x,y,cx,cy,eq,ly):
        no=proj(cx,1)
        exists=give(-no.f,y,ly,pair(proj(cy,0),eq))
        return absurd(exists,no,EQ(a,w))
    return tri(a,w,lambda l:rule(w,a,cw,ca,other,l),lambda e:e,
               lambda l:rule(a,w,ca,cw,same,l))


class Columns(Covers):
    def valid(self,m,a):return canonical(self.bits,self.U,m,self.v,a)

    def column(self,m,a):
        return lambda j,i:AND(LT(j,suc(m)),self.digit(a,j,i))

    def bit(self,src,x,i):
        z=V(3127)
        return Bex(z,self.p,AND(self.evaluate(src,x,z),self.field(z,i)))

    def matches(self,m,j,a,x,u):
        i=V(3027)
        test=iff(self.digit(u,j,i),self.bit(self.column(m,a),x,i))
        return AND(self.valid(m,a),Ball(i,self.v,test))

    def apart(self,m,a,w,ca,cw,diff,room):
        src,dst=self.column(m,a),self.column(m,w)
        same=hyp(self.equivalent(src,dst))
        t,i=vs(3015,2)
        lt,li=given([LT(t,suc(m)),LT(i,self.v)])
        both=many(same,(t,lt_le(lt,room)),(i,li))
        def direction(z,way):
            digit=self.digit(z,t,i)
            return intro(digit,proj(use(way,pair(lt,hyp(digit))),1))
        raw=pair(direction(a,proj(both,0)),direction(w,proj(both,1)))
        bits=intro_all([(t,suc(m)),(i,self.v)],raw)
        check(agree(self.bits,self.U,m,self.v,a,w),bits)
        eq=canonical_equal(self.bits,self.U,m,self.v,a,w,ca,cw,bits)
        return prove_by_contra(same.f,eq,diff)

    def padded(self,m,a,w,d,bound):
        j,i=vs(3118,2)
        high=hyp(LT(d,j))
        def direction(x,y):
            cell=self.column(m,x)(j,i)
            below=le_le(D.from_succ(j,m,proj(hyp(cell),0)),bound)
            return intro(cell,absurd(high,below,self.column(m,y)(j,i)))
        agree=pair(direction(a,w),direction(w,a))
        bits=intro_all([(i,self.v)],agree)
        return intro_all([(j,self.c)],intro(high.f,bits))

    def read_bit(self,src,x,lx,z,lz,eval_z,i):
        bit=self.bit(src,x,i)
        digit=self.field(z,i)
        r=V(3128)
        def unpack(lr,data):
            value,read=split(data)
            eq=self.unique(src,x,lx,r,lr,z,lz,value,eval_z)
            return rw(eq,lambda s:self.field(s,i),read)
        forward=get(hyp(bit),r,unpack)
        back=give(bit,z,lz,pair(eval_z,hyp(digit)))
        return pair(intro(bit,forward),intro(digit,back))

    def common_root(self,src,dst,x,lx,first,second,roots):
        z,w=vs(3129,2)
        i=V(7088)
        li=hyp(LT(i,self.v))
        def left_value(lz,A):
            def right_value(lw,B):
                at_z=self.read_bit(src,x,lx,z,lz,A,i)
                at_w=self.read_bit(dst,x,lx,w,lw,B,i)
                match=together(reverse(inst(first,i,li)),inst(second,i,li))
                hit=together(together(reverse(at_z),match),at_w)
                both=intro_all([(i,self.v)],hit)
                eq=use(many(self.sep,(z,lz),(w,lw)),both)
                same=rw(flip(eq),lambda s:self.evaluate(dst,x,s),B)
                return apply(many(roots,(x,lx),(z,lz)),A,same)
            return get(self.total(dst,x,lx),w,right_value)
        return get(self.total(src,x,lx),z,left_value)

    def interpolate(self,m,d,room,bound):
        j,a,x,u,w=vs(6485,5)
        f=V(6760)
        diff=hyp(-EQ(a,w))
        src,dst=self.column(m,a),self.column(m,w)
        lx=hyp(LT(x,self.p))
        A,B=given([self.matches(m,j,t,x,u) for t in (a,w)])
        def result(lf,deg,root):
            cases0=intro_all([(x,self.p),(u,self.U)],intros([A.f,B.f],root))
            body=AND(self.degree(f,d),cases0.f)
            return give(Bex(f,self.U,body),f,lf,pair(deg,cases0))
        def valid(both):
            apart=self.apart(m,a,w,*split(both),diff,room)
            tail=self.padded(m,a,w,d,bound)
            witness=apply(self.cover(src,dst,d),apart,tail)
            def got(lf,record):
                deg,roots=split(record)
                root=self.common_root(src,dst,x,lx,proj(A,1),proj(B,1),roots)
                return result(lf,deg,root)
            return get(witness,f,got)
        def invalid(no):
            pc=lt_le(at(D.zgt,m),room)
            impossible=absurd(pair(proj(A,0),proj(B,0)),no,self.vanishes(f,x))
            return get(self.constant_one(d,pc),f,lambda lf,deg:result(lf,deg,impossible))
        body=decide(AND(self.valid(m,a),self.valid(m,w)),valid,invalid)
        return intro_all([(j,self.c),(a,self.U),(w,self.U)],intro(diff.f,body))


def prove(directory,path):
    setup(path)
    W.subst_lemma=cache(W.subst_lemma)
    P.init()
    b=Book(Path(directory)/'capacity.lk')
    args=vs(3053,5)
    vec=Columns(b,Radix(b,0),*args)
    m,d=vs(3131,2)
    room,bound=given([LE(suc(m),vec.c),LE(m,d)])
    hs=[*vec.inputs(),vec.ops.field,vec.ops.xor,room,bound]
    finish(close([*args,m,d],hs,vec.interpolate(m,d,room,bound)))


if __name__=='__main__':prove(*sys.argv[1:])

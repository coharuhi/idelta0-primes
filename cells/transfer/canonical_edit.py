"""An edit always produces the least positive representative of its
coefficient vector. This property does not refer to the edit or its reader."""
from edit_realize import *
from neighbours import iff


def agree(bits,U,m,v,a,z):
    t,i=vs(3015,2)
    addr=add(mul(v,t),i)
    hit=iff(bits.bit(U,a,addr),bits.bit(U,z,addr))
    return every([(t,suc(m)),(i,v)],hit)


def canonical(bits,U,m,v,a):
    z=V(3017)
    return AND(LT(W.Z,a),-Bex(z,a,AND(LT(W.Z,z),agree(bits,U,m,v,a,z))))


class Representative:
    def __init__(self,edit):
        self.e=edit
        self.r=edit.r

    def transfer(self,j,h,lh,slot,a,z,x,old,same):
        r,e=self.r,self.e
        i=V(2941)
        li=hyp(LT(i,r.b))
        bit=inst(old,i,li)
        if r.is_long:
            low=r.position_in_word(j,i)
            fit=hyp(LT(low,r.b))
            pc=hyp(LT(W.Z,r.t.cols))
            size=hyp(r.coverage())
            limit=H(size,fit) if size.f>0 else lt_le(fit,size)
            small=le_lt(D.in_sum(mul(r.t.cols,i),j),limit)
            bad=lt_le(small,D.times_l(pc,hyp(LE(e.width,i))))
            bound=prove_by_contra(LE(e.width,i),bad,pa(15,mul(r.t.cols,i)))
            bit=use(bit,fit)
        else:bound=li
        t,p=vs(3018,2)
        located=law(e.places,e.m,r.L,h,e.inputs()[0],D.from_succ(h,r.L,lh),slot)
        def at_place(lt,record):
            small,power=split(record)
            def read(u):
                address=lambda q:r.bits.bit(r.U,u,add(mul(e.width,q),i))
                formula=r.read_bit(h,u,i)
                def extract(_,data):
                    other,value=split(data)
                    eq=r.book.same_log(h,parts(power,[0,0]),p,parts(other,[0,1]),t,parts(power,[0,1]))
                    return rw(eq,address,value)
                out=get(hyp(formula),p,extract)
                back=give(formula,t,lt_trans(small,next_gt(h)),pair(power,hyp(address(t))))
                return pair(intro(formula,out),intro(address(t),back))
            return together(together(read(a),many(same,(t,lt),(i,bound))),reverse(read(z)))
        valid=together(bit,get(located,t,at_place))
        out=intro(fit.f,valid) if r.is_long else valid
        return check(r.project(h,j,z,x),intro_all([(i,r.b)],out))

    def prove(self,j,a,chosen):
        r,e=self.r,self.e
        z=V(3020)
        c,h,x,k,y=vs(8138,5)
        goal=canonical(r.bits,r.U,e.m,e.width,a)
        bad=-proj(hyp(goal),1).f
        valid,best=split(chosen)
        pos,choices=split(valid)
        args=edit_args(r,c,h,x)
        lc,lh,lx=given([LT(t,n) for t,n in args])
        found=hyp(picked(r,c,h,x))
        now,past=split(use(many(choices,(c,lc),(h,lh),(x,lx)),found))
        def smaller(lz,data):
            positive,same=split(data)
            current=self.transfer(j,h,lh,proj(found,0),a,z,x,now,same)
            lk,slot,ly,row=given([LT(k,h),dy(k),LT(y,r.N),r.slot(c,k,y)])
            saved=use(inst(use(inst(past,k,lk),slot),y,ly),row)
            earlier=self.transfer(j,k,lt_trans(lk,lh),slot,a,z,y,saved,same)
            kept=intro_all([(k,h)],intro(slot.f,intro_all([(y,r.N)],intro(row.f,earlier))))
            all_edits=intro_all(args,intro(found.f,pair(current,kept)))
            return give(-best.f,z,lz,pair(positive,all_edits))
        least=prove_by_contra(bad,get(hyp(bad),z,smaller),best)
        return check(goal,pair(pos,least))


def prove(directory,path):
    setup(path)
    W.subst_lemma=cache(W.subst_lemma)
    P.init()
    b=Book(Path(directory)/'capacity.lk')
    bits=Radix(b,0)
    places=EditPlaces(Growth(b)).lemma()
    m,d,j=vs(8160,3)
    a=V(3026)
    def side(long):
        r=TestReader(b,bits,long)
        e=Edited(r,m,d,places)
        args=[r.N,r.L,r.b,r.U,m]
        inputs=[e.inputs()[0]]
        if long:
            args.extend([r.t.cols,j])
            inputs.extend(given([LT(W.Z,r.t.cols),hyp(r.coverage()).f]))
        col=j if long else None
        ref=hyp(chosen_candidate(r,col,a))
        return close([*args,a],[*inputs,ref],Representative(e).prove(col,a,ref))
    finish(pair(side(True),side(False)))


if __name__=='__main__':prove(*sys.argv[1:])

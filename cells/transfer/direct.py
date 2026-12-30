"""Direct long comparisons with no auxiliary copy in field order."""
from indexed import Indexed
from dyadic import Powers
from aligned import Bits, SliceIntervals, within
from slices import *


class Direct(Indexed):
    def prepare_assignment(self,s):
        pos=s.pH
        for _ in range(4):pos=product(pos,pos)
        return cut(pos,s.select())

    def prepare_records(self):
        s=self.sample
        power=law(Powers(s.b).least(),s.w,self.D,s.top)
        self.bits=Bits(self.C)
        self.intervals=SliceIntervals(self,self.bits,power)
        self.cover=self.intervals.lemma()
        self.shift=V(6841)
        self.tag=V(6814)
        self.ordered=hyp(self.comparison(self.tag,self.shift))
        self.placement=self.direct_assignment()

    def comparison(self,k,m):
        s=self.sample
        x,z=vs(7300,2)
        def ordered(swap):
            left=IF(probe(self.C,k,x),s.direct_test(s.f,z,swap))
            right=IF(s.direct_test(s.f,z,not swap),probe(self.C,add(k,self.P),x))
            same=self.bits.xor(self.D,m,x,z)
            return every([(x,self.D),(z,self.D)],IF(same,AND(left,right)))
        return OR(ordered(False),ordered(True))

    def record_args(self):
        s=self.sample
        return [(self.shift,self.D),(s.seed,self.C.codes),*[(q,s.d) for q in s.A],(s.f,s.L)]

    def records(self):
        k=self.tag
        data=AND(self.sample.inside.f,self.ordered.f)
        return Ball(k,self.C.codes,IF(self.rows0.long(k),some(self.record_args(),data)))

    def direct_assignment(self):
        """One key per mask, with predictions for every matched pair."""
        s,I=self.sample,self.intervals
        c,h=V(7112),V(7130)
        x,y,j=I.x,I.y,I.j
        lx,lj,ly=given([LT(x,self.D),LT(j,self.p),LT(y,self.P)])
        z=add(mul(j,self.P),y)
        where=hyp(self.bits.xor(self.D,self.shift,x,z))
        goal=Bex(h,self.cap,I.inputs(self.shift,self.tag,h))
        def ready(lc,proof):
            low,high,across=split(inst(proof,s.f,s.lf),3)
            inside=within(self.C.high[3],lj,ly)
            lz=H(pa(12,self.P,self.p),L(lift(pa(12,self.P,j),lambda m:add(m,y)),inside))
            choices=inst(across,z,lz)
            def orientation(rows,swapped):
                key=s.key(c,s.f,W.O if swapped else W.Z)
                lh=high if swapped else low
                accepted=many(s.public,(key,lh),(j,lj),(y,ly))
                hits=use(many(rows,(x,lx),(z,lz)),where)
                result=s.adapt(hits,proj(choices,int(swapped)),accepted)
                points=intro_all([(x,self.D),(j,self.p),(y,self.P)],intro(where.f,result))
                return give(goal,key,lh,points)
            _,l,r=W.expr[self.ordered.f]
            return cases(self.ordered,orientation(hyp(l),False),orientation(hyp(r),True))
        return get(self.slice_assignment,c,ready)

    def controls(self,h):
        return W.sub(self.intervals.controls.f,self.intervals.h,h)

    def long_entry(self,k,h,y):
        m=self.shift
        return Bex(m,self.D,AND(self.controls(h),self.intervals.inputs(m,k,h)))

    def certify_all(self,h,lh):
        b=V(7295)
        lb=hyp(LT(b,self.p))
        laws=many(self.banks,(h,lh),(b,lb))
        o=self.long_offset(h,b)
        evidence=use(at(self.iso,o),proj(laws,0))
        result=pair(hyp(self.qualified(o)),use(evidence,proj(laws,1)))
        general=intro_all([(b,self.p)],intro(self.qualified(o),result))
        return check(self.controls(h),general)

    def full_assignment(self):
        k,y,h=vs(6814,3)
        U=self.C.codes
        lk,mark=given([LT(k,U),self.rows0.long(k)])
        entry=self.long_entry(k,h,y)
        covered=Bex(h,U,AND(self.long(h),entry))
        def unpack(lm,ls,l0,l1,l2,lf,data):
            where,tests=split(data)
            placed=self.placement
            for witness in [l0,l1,l2,where,lf,tests]:placed=cut(witness,placed)
            def got(lh,point):
                ready=pair(self.certify_all(h,lh),point)
                proof=give(entry,self.shift,lm,ready)
                return give(covered,h,lt_le(lh,self.fits),pair(lh,proof))
            return get(placed,h,got)
        row=use(inst(self.material,k,lk),mark)
        wrapped=wrap_ex(row,[t for t,_ in self.record_args()],unpack)
        answer=intro_all([(k,U)],intro(mark.f,wrapped))
        return check(self.assignments()[1].f,answer)

    def decode_entry(self,gain,k,h,data,bad):
        C,n,p=self.C,self.P,self.p
        m,x,y,z=vs(7302,4)
        def assigned(lm,facts):
            controls,points=split(facts)
            covered=law(self.cover,m,k,h,controls,points)
            def open0(bx,by,prem):
                gx,gy,beyond=split(prem,3)
                def lift(T):
                    final=take(covered,(x,bx,gx),(y,by,gy),T)
                    small=hyp(LE(z,self.r))
                    cap=C.derive(x,add(y,twice(mul(p,self.err))),final,
                                 P.scale(n,small),P.scale(p,self.slices_room))
                    strict=prove_by_contra(small.f,cap,beyond)
                    return give(self.many_slices(h),z,T[1],pair(T[2],strict))
                return read([(self.howmany(h),p,z)],lift)
            return wrap_ex(bad,[x,y],open0)
        return get(data,m,assigned)


def prove(C):
    t=Direct(C)
    return close(t.all_args(),t.guards(),pack(*t.shown(),t.conflict()))


if __name__=='__main__':export(prove,*sys.argv[1:])

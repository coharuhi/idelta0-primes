"""Private construction format ONLY. G is the canonical interval graph.
Each 'wide' here requests an instance of tree15.lk. This intermediate
artifact must be expanded to ordinary proof lines before checking.
"""
from actual import *
import span
import smooth as Y
from wide_depth import WIDE_DEPTH


def interface(constants):
    h,b,u,r,n,c=xs=vs(2290,6)
    Z,O=W.Z,W.O
    i,l,a,x,y,w,j=vs(2262,7)
    f=R(i,Z)
    def rate(l,a,v):
        return W.syntax('G',h,b,u,r,add(n,c),add(l,a),v,i,j,f)
    total=All([l,a],chain(LT(Z,a),LE(add(l,a),n),Bex(x,suc(c),rate(l,a,x))))
    unique=All([l,a,x,y],chain(LT(Z,a),rate(l,a,x),rate(l,a,y),EQ(x,y)))
    unit=Ball(l,n,AND(IF(R(l,Z),rate(l,O,c)),IF(-R(l,Z),rate(l,O,Z))))
    join=All([l,a,x,y,w],chain(LT(Z,a),rate(l,a,x),rate(add(l,a),a,y),rate(l,twice(a),w),
                      AND(LE(twice(w),add(add(x,y),twice(O))),LE(add(x,y),add(twice(w),twice(O))))))
    def const(flag):
        promise=Ball(i,n,f if flag else -f)
        return IF(promise,W.A(y,IF(rate(Z,n,y),EQ(y,c if flag else Z))))
    guards=[*span.frame(h,b,u,r),LT(Z,h),LE(n,span.up(h,WIDE_DEPTH)),LE(c,span.up(h,9)),Y.dy(n)]
    conclusion=conj(total,unique,unit,join,const(False),const(True))
    raw=W.fact(chain(*guards,conclusion),W.line('wide',*xs,i,j,f))
    parts=split(apply(raw,*map(hyp,guards)),5)
    body=parts[-1] if constants else pack(*parts[:4])
    return gens(xs,intros(guards,body))


if __name__=='__main__':
    span.start(sys.argv[1])
    W.finish(interface(len(sys.argv)>2))

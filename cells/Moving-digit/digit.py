"""Use the moving boundary digit in the p^2 outer proof.
Requires the sources in the separate Two-ranks kit.
"""
from pathlib import Path
import os,sys
kit=Path(os.environ['TWO_RANKS']).resolve()
sys.path.insert(0,str(kit/'cells'))
from square import *
import square,spread,positive,sweep


def passes_here(y,word,j):
    def agree(i):
        def decode(d,L0,T,z,a,b,c,r,u,t):
            where=mul(L0,T)
            return And(rank(i,d,q),rank(plus(J),L0,q),rankp(tw(i),T),
                       digit(y,d,q,a),digit(y,mul(q,d),X,z),
                       digit(word,where,p,b),digit(word,mul(where,p),p,c),
                       digit(word,d,q,t),evaluate(z,K,b,r),
                       fma(c,r,a,u),digit(u,O,q,t))
        return ex([X,X,X,X,q,p,p,p,p,q],decode)
    return all0(j,agree)


def moving_cell(j,word):
    # The source offset q*d is already K^2*d in spread.occupied.
    def threshold(d,r0,miss,t,lst):
        def witness(i):
            more=lt(plus(add(i,miss)),K)
            def value(a):
                asc=imp(more,ex(p,lambda b:both(packed(lst,plus(i),b),lt(a,b))))
                return And(packed(lst,i,a),asc,spread.occupied(j,word,t,a))
            return imp(lt(add(i,miss),K),ex(p,value))
        return And(rank(j,d,q),digit(word,d,q,r0),le(sq(miss),r0),all0(K,witness))
    return ex([X,q,K,p,X],threshold)


def move_mask(j,t,x,z):
    # jbits=2k*(J+1). The slot of a mask stores 3v bits.
    # Low 4k positions map to two base-q digits and the next
    # 2v positions map to b,c. Any remaining bits are unused.
    def at_position(i):
        def req(l,k):
            old=both(eq(j,plus(l)),le(t,k))
            now=both(eq(j,l),lt(add(width,k),t))
            wordpart=both(lt(k,tw(tw(kbits))),eq(i,add(mul(tw(kbits),l),k)))
            seedpart=ex(tw(v),lambda h:And(eq(k,add(tw(tw(kbits)),h)),
                           eq(i,sm(Jbits,mul(tw(v),l),h))))
            return And(either(old,now),either(wordpart,seedpart),
                       bit(masklist,add(mul(width,l),k),O))
        toggle=ex([plus(J),width],req)
        return ex([two,two,two],lambda u,y,b:And(bit(x,i,u),bit(z,i,y),parity(add(u,b),y),
                                                 iff(eq(b,O),toggle)))
    return all0(H,at_position)


def install(level=0):
    square.install(level)
    sweep.span=tagbits # variable 14, number of ticks now 2*width
    spread.passes=passes_here
    positive.cell=moving_cell
    square.shifted=move_mask


if __name__=='__main__':
    a=argparse.ArgumentParser(description=__doc__)
    a.add_argument('out',type=Path)
    a.add_argument('--level',type=int,default=0)
    args=a.parse_args()
    args.weights=kit/'proofs/weights.goal'
    install(args.level)
    import deduce
    deduce.main(args)
    j,t=V(100),V(101)
    assert polarity(sweep.value(j,t))
    print("Moving digit, one positive R.")

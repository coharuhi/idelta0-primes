"""Common encodings and field operations. All returned references are primitive."""
from pathlib import Path
import sys
sys.path.append(str(Path(__file__).resolve().parents[1]/"matrix"))
from arith import *

# See notes/Encoding.md. X=2^H is the ambient size used for the counter frame.
# Big=2^(1024 H) bounds coded witnesses, p=2^v is the field size.
parameters=(
    'n H X Big p v ell q K kbits A J Jbits tagbits '
    'design width seedbits seeds r r0 coeffs sourcecols '
    'eta_inv structure tapeheight radix predecessor '
    'oldcode edited_slot replacement S'
).split()
for k,name in enumerate(parameters):globals()[name]=V(1+k)
module={}
def init(path):module['counter']=CounterTemplate(path)


def cnt(N,ans,graph):
    # The right-hand side is total also outside the index interval.
    def weight(i,u):
        return both(imp(lt(i,N),graph(i,u)),imp(le(N,i),eq(u,Z)))
    return module['counter'].apply(X,tapeheight,radix,predecessor,N,ans,weight)


def dy(x):
    return both(lt(Z,x),all0([plus(x),plus(x)],lambda a,b:
        imp(both(eq(x,mul(a,b)),lt(O,a)),ex(plus(a),lambda k:eq(a,tw(k))))))


def rankp(i,d):
    # d=p^i. All possible witnesses d<Big have ordinal << p-1.
    return And(dy(d),ex([plus(d),plus(d)],lambda t,s:
        both(eq(add(d,t),plus(mul(p,t))),eq(add(t,s),add(mul(p,s),i)))))


def binpower(i,d):
    # i=av+j, d=p^a 2^j. Use p^j 2^j=1 mod 2p-1 to read 2^j.
    return mark('power of two',ex([Big,v,Big,Big,p,Big],lambda a,j,r,e,t,s:
        And(eq(i,add(mul(a,v),j)),rankp(a,r),rankp(j,e),
            eq(add(mul(e,t),s),plus(mul(tw(p),s))),eq(d,mul(r,t)))))


def digit(c,place,base,value):
    # Floor(c/place) = base*r+value, 0<=value<base.
    return both(lt(value,base),ex(plus(c),lambda r:
        both(le(mul(place,add(mul(base,r),value)),c),
             lt(c,mul(place,plus(add(mul(base,r),value)))))))


def cut(c,i,base,value):
    return mark('bit or slice',ex(Big,lambda d:both(binpower(i,d),digit(c,d,base,value))))


def bit(c,i,value):return cut(c,i,two,value)
def packed(c,i,value):
    return mark('field digit',ex(Big,lambda d:both(rankp(i,d),digit(c,d,p,value))))


def parity(x,b):
    return both(lt(b,two),ex(plus(x),lambda k:eq(x,add(tw(k),b))))


def xor(x,y,z,bits=v):
    return all0(bits,lambda j:ex([two,two,two],lambda a,b,c:
        And(bit(x,j,a),bit(y,j,b),bit(z,j,c),parity(add(a,b),c))))


def fm(x,y,z):
    # Product in the fixed binary basis. At output position d sum
    # C[d,i,j] x[i] y[j] over i,j using one parity bit of state.
    def position(d):
        def walk(tape):
            def term(k):
                return ex([v,v,two,two,two,two,two],lambda i,j,a,b,c,r,s:
                    And(eq(k,add(mul(i,v),j)),bit(x,i,a),bit(y,j,b),
                        bit(structure,add(mul(d,sq(v)),k),c),
                        bit(tape,k,r),bit(tape,plus(k),s),
                        parity(add(r,prod(a,b,c)),s)))
            return And(bit(tape,Z,Z),all0(sq(v),term),
                       ex(two,lambda s:both(bit(tape,sq(v),s),bit(z,d,s))))
        return ex(Big,walk)
    return mark('field multiply',all0(v,position))


def horner(m,x,out,coefficient):
    # Read coefficients in descending order. The accumulator is a tape
    # of m+1 field elements. The argument and the result are field elements.
    def run(l):
        def step(i):
            return ex([m,p,p,p,p],lambda j,a,b,r,c:
                And(eq(plus(add(i,j)),m),packed(l,i,a),packed(l,plus(i),b),
                    fm(x,a,r),coefficient(j,c),xor(r,c,b)))
        return And(packed(l,Z,Z),all0(m,step),packed(l,m,out))
    return ex(Big,run)


def evaluate(word,m,x,u):
    return horner(m,x,u,lambda i,c:packed(word,i,c))

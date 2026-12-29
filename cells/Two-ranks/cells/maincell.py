"""Main induction formula for the cell argument with a single common list."""
from signs import *
import argparse

def omega(L,seedarg,x,y,u):
    # Recover the three field elements in the row at index L.
    def address(a,b,c):
        packed0=add(x,mul(p,add(y,mul(p,u))))
        def position(k):
            # One column of a design row in [width] x [design*width^2].
            loc=add(k,mul(width,line(a,b,c,k)))
            return ex(two,lambda bit0:both(bit(packed0,k,bit0),bit(seedarg,loc,bit0)))
        return both(row(L,a,b,c),all0(width,position))
    return ex([design]*3,address)



def generated(idx,word):
    def generate(a,b,c,seedarg):
        def place(i):
            return ex(two,lambda bit0:both(short_bit(S,i,a,b,c,bit0),bit(seedarg,i,bit0)))
        def value(i):
            return ex([p,p,p,two],lambda x,y,u,d:And(
                omega(i,seedarg,x,y,u),long_bit(x,y,u,d),bit(word,i,d)))
        return And(eq(idx,add(a,mul(p,add(b,mul(p,c))))),
                   all0(seedbits,place),all0(H,value))
    return mark('master sample word',ex([p,p,p,seeds],generate))


def count(j,m):
    def weight(i,w):
        def has(z):
            return And(generated(i,z),lt(w,two),iff(cell(j,z),eq(w,O)))
        return ex(X,has)
    return mark('sample count',cnt(cube(p),m,weight))


def lower(j,m):
    return le(mul(K,cube(p)),add(mul(K,m),mul(mul(three,j),cube(p))))


def level_ok(j):
    return mark('cell score lower bound',imp(le(j,J),ex(radix,lambda m:both(count(j,m),lower(j,m)))))


def instance(j,f):
    zero=change(f,j,Z)
    step=Forall(j,imp(f,change(f,j,plus(j))))
    last=Forall(j,f)
    return imp(zero,imp(step,last))


def make_instance(inputs,out):
    init(inputs)
    j=V(100)
    f=level_ok(j)
    assert bounded[abs(f)] and 100 in vars_of(f)
    th=instance(j,f)
    form=th
    xs=[V(i) for i in vars_of(th)]
    for x in xs:form=Forall(x,form)
    assert not free[abs(form)]
    out.mkdir(exist_ok=True,parents=True)
    write_goal(form,out/'instance.goal')
    with open(out/'instance.lk','w') as stream:
        m=write_declarations([form],stream)
        print('ind',m[j],m[f],file=stream)
        for k,x in enumerate(xs,1):
            print('all',k,m[x],m[th],m[x],file=stream)
            th=Forall(x,th)
        print('end',len(xs)+1,file=stream)
    with open(out/'stages.txt','w') as stream:
        print('  symbols   rank  R atoms     component (max over instances)',file=stream)
        for name,(size,d,uses_) in stages.items():
            print(f'{size:9} {d:6} {uses_:8}     {name}',file=stream)
        print('free variables of the open matrix',vars_of(f),file=stream)
        print('distinct declarations for the matrix',len(reachable([f])),file=stream)
        print('universally closed induction axiom',length[abs(form)]+int(form<0),file=stream)
    print((out/'stages.txt').read_text())


if __name__=='__main__':
    args=argparse.ArgumentParser(description=__doc__)
    args.add_argument('weights',type=Path)
    args.add_argument('out',type=Path)
    opts=args.parse_args()
    make_instance(opts.weights,opts.out)

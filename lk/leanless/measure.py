"""Count actual predicate dependencies amongst applications. Not part of verification."""
from collections import Counter
import sys


def analyze(filename):
    depth=bytearray([0])
    wide=bytearray([0])
    instances=Counter()
    depths=Counter()
    forms=Counter()
    all_forms=Counter()
    tags=Counter()
    with open(filename,'rb') as f:
        for row in f:
            op=row.partition(b' ')[0].strip()
            if op in (b'0',b'1',b'v',b'+',b'*'):
                depth.append(0)
                wide.append(0)
            elif op in (b'R',b'=',b'<',b'E',b'|'):
                _,x,y=row.split()
                x,y=abs(int(x)),abs(int(y))
                depth.append(max(depth[x],depth[y]))
                wide.append(max(wide[x],wide[y]))
            elif op in (b'S',b'G',b'sum',b'wide'):
                args=list(map(int,row.split()[1:]))
                i=abs(args[-1])
                n=depth[i]+1
                w=wide[i]+(op in (b'G',b'wide'))
                if op in (b'S',b'G'):
                    depth.append(n)
                    wide.append(w)
                    all_forms[(op,n,w)]+=1
                else:
                    instances[op]+=1
                    depths[(op,n,w)]+=1
                    forms[(op,*args[:-4],*args[-3:])]+=1
                    tags[(op,*args[-3:])]+=1
    print(filename,len(depth)-1,'syntax nodes')
    print('Instances',instances,'different arguments ignoring cap',len(forms),'distinct raw weights',len(tags))
    print('Uses at (full depth, wide depth)')
    for k,n in sorted(depths.items()):print(k,n)
    print('Graphs with (full depth, wide depth)')
    for k,n in sorted(all_forms.items()):print(k,n)


if __name__=='__main__':analyze(sys.argv[1])

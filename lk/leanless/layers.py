"""Audit syntactic dependency depth and the occurrence of wide graphs in weights."""
from collections import Counter
import sys
def count(path):
    stack=bytearray([0])
    rows=Counter()
    for line in open(path,'rb'):
        op=line[:2]
        if op in (b'0\n',b'1\n',b'+ ',b'* ',b'v '):stack.append(0)
        elif op in (b'R ',b'= ',b'< ',b'E ',b'| '):
            _,a,b=line.split()
            x,y=stack[abs(int(a))],stack[abs(int(b))]
            stack.append(max(x%128,y%128)|((x|y)&128))
        elif op in (b'S ',b'G ',b'su',b'wi'):
            k=line.split()[0]
            x=stack[abs(int(line.rsplit(None,1)[-1]))]
            if x%128==127:raise ValueError('depth overflow')
            wide=x>=128 or k in (b'G',b'wide')
            rows[x%128+1,wide,k]+=1
            if len(k)==1:stack.append(x%128+1+(128 if wide else 0))
    print('depth  short-only laws / graphs  other short laws / graphs  wide laws / graphs')
    for d in range(1,1+max(x[0] for x in rows)):
        print(d,*(rows[d,flag,t] for flag,t in [(0,b'sum'),(0,b'S'),(1,b'sum'),(1,b'S'),(1,b'wide'),(1,b'G')]),sep='\t')
if __name__=='__main__':count(sys.argv[1] if len(sys.argv)>1 else 'certs/wphp.lk')

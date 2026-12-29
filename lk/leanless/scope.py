"""Profile the wide graphs inside summation weights in the original LK stream.
Depth in this report always refers to the original syntax. This diagnostic
does not participate in proof checking.
"""
import sys
from collections import Counter


def scope(path):
    depth=bytearray([0])
    full=bytearray([0])
    visible=bytearray([0])
    key={}
    counts=Counter()
    laws={}
    with open(path,'rb') as src:
        for i,line in enumerate(src,1):
            t=line[:2]
            if t in (b'0\n',b'1\n',b'v ',b'+ ',b'* '):
                d=a=b=0
            elif t in (b'R ',b'= ',b'< ',b'E ',b'| '):
                _,x,y=line.split()
                x,y=abs(int(x)),abs(int(y))
                d=max(depth[x],depth[y])
                a=full[x]|full[y]
                b=visible[x]|visible[y]
            elif t in (b'S ',b'G ',b'su',b'wi'):
                op,*values=line.split()
                r=abs(int(values[-1]))
                d=depth[r]+1
                a,b=full[r],visible[r]
                counts[op,d,a,b]+=1
                if op==b'wide':
                    laws.setdefault((d,int(values[-1])),[]).append((i,int(values[5])))
                if len(op)>1:continue
                if op==b'G':
                    b=key.setdefault(d,1<<len(key))
                    a|=b
            else:continue
            depth.append(d)
            full.append(a)
            visible.append(b)
    def show(m):
        return ','.join(str(k) for k,v in sorted(key.items()) if m&v) or '-'
    print('Instruction, original depth, all wide depths in weight, outermost wide depths in weight, count')
    for (op,d,a,b),n in sorted(counts.items()):
        if op in [b'sum',b'wide']:print(op.decode(),d,show(a),show(b),n)
    for symbol in [b'sum',b'wide',b'S',b'G']:
        rows=Counter()
        for (op,d,a,b),n in counts.items():
            if op==symbol:rows[show(a)]+=n
        print(symbol.decode(),'by all wide depths in weight',sorted(rows.items()))
    print('Wide law sites grouped by depth and literal weight formula reference')
    for key,v in laws.items():print(*key,'(line, argument 6)',v)


if __name__=='__main__':scope(sys.argv[1] if len(sys.argv)>1 else 'certs/wphp.lk')

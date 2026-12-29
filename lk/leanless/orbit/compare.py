"""Diagnostic only for an extended *intermediate* goal.
Map each original S/G in the independently supplied statement to matching
source syntax by structural equality. Emit an extra cut against that precise
conclusion and end with 1=1. Passing tests the link, never certifies WPHP.
The input must end in a single end command. Existing byte offsets stay fixed.
"""
from pathlib import Path
from array import array
import sys,gzip

syntax=set(b'v01+*R=<E|GS')


def compare(path,goal,output):
    table={}
    actual=[None]
    names=[None]
    for row in goal.open('rb'):
        op,*fields=row.split()
        if op==b'goal':
            g=int(fields[0])
            break
        assert len(op)==1 and op[0] in syntax
        table[(op,*map(int,fields))]=len(names)
        names.append((op,*map(int,fields)))
        actual.append(0)
    src=array('i',[0])
    def num(x):return src[x] if x>0 else -src[-x]
    def emit(*row):
        print(*row,file=output)
    count=0
    stream=gzip.open(path,'rb') if str(path).endswith('.gz') else path.open('rb')
    for line in stream:
        if line.startswith(b'end '):
            proof=int(line[4:])
            break
        if output is not None:output.buffer.write(line)
        if line[0] in syntax and line[1]<=32:
            op,*args=line.split()
            ref=(op,int(args[0])) if op==b'v' else (op,*map(num,map(int,args)))
            i=table.get(ref,0)
            if i:actual[i]=len(src)
            src.append(i)
        elif line.startswith(b'keep'):count=len(line.split())-1
        else:count+=1
    assert stream.read()==b''
    print('matched',sum(bool(x) for x in actual),'of',len(names)-1,'goal nodes,',
        sum(row and bool(actual[j]) and row[0] in (b'S',b'G') or 0 for j,row in enumerate(names)),'graphs',
        'body declarations',len(src)-1,'proofs',count,'root',actual[abs(g)],file=sys.stderr)
    n=len(src)-1
    def obtain(i):
        nonlocal n
        if i<0:return -obtain(-i)
        if actual[i]:return actual[i]
        op,*args=names[i]
        if op in (b'S',b'G'):raise ValueError((i,op,args))
        fields=args if op==b'v' else list(map(obtain,args))
        if output is not None:emit(op.decode(),*fields)
        n+=1
        actual[i]=n
        return n
    target=obtain(g)
    if output is not None:
        emit(1)
        emit('refl',n+1)
        emit('w',count+1,-target)
        emit('cut',proof,count+2,target)
        emit('end',count+3)
    print('target',target,'extra declarations',n-len(src)+2,file=sys.stderr)

if __name__=='__main__':
    compare(Path(sys.argv[1]),Path(sys.argv[2]),sys.stdout if 'emit' in sys.argv else None)

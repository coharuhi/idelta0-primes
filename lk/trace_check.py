"""Replay generic proof instructions. Only proved closed schemas can be exported."""
from schema_kernel import *
import json,sys

def publish(proof,sym,params,renaming):
    d=definitions[sym]
    need(len(d.numbers)==5 and len(d.ports)==2 and not d.predicates,'definition signature')
    need(not proof.hyps,'open hypotheses')
    need(len(params)==6 and len(set(params))==6 and all(map(variable,params)),'export parameters')
    f=proof.conclusion
    need(not letters[abs(f)] and not fv[abs(f)]&~sum(fv[x] for x in params),'open symbols')
    out=[]
    indices={}
    def emit(*row):
        if row not in indices:
            out.append(' '.join(map(str,row)))
            indices[row]=len(out)
        return indices[row]
    @cache
    def visit(k,scope):
        if k<0:return -visit(-k,scope)
        op,*fields=nodes[k]
        if op=='v':
            for old,fresh in reversed(scope):
                if k==old:return emit('v',fresh)
            need(k in params,'free number')
            return emit('a',params.index(k))
        if op=='E':
            x,g=fields
            old=nodes[x][1]
            fresh=renaming.get(old,old)
            need(type(fresh)==int and 0<=fresh<4096,'binder range')
            need(all(a==x or b!=fresh for a,b in scope),'binder collision')
            arg=emit('v',fresh)
            return emit('E',arg,visit(g,scope+((x,fresh),)))
        if op=='call':
            g,*actual=fields
            tag,key,*xs=nodes[g]
            need(tag=='fn' and key==sym,'unexported definition')
            need(len(xs)==5 and len(actual)==2,'definition interface')
            return emit('D',*(visit(j,scope) for j in [*xs,*actual]))
        need(op in ('0','1','+','*','=','<','R','|'),'export operation')
        return emit(op,*(visit(i,scope) for i in fields))
    target=visit(f,())
    out.append('result '+str(target))
    return '\n'.join(out)+'\n'

def replay(path,root):
    values={}
    proofs={}
    results={}
    symbols=set()
    counts={'steps':0,'proofs':0,'definitions':0}
    def ref(i):
        need(type(i)==int and i!=0,'reference')
        v=values[abs(i)]
        if i>0:return v
        need(check_sort(v,'formula'),'negative term or predicate')
        return -v
    def cert(i):
        need(type(i)==int and i>0,'judgment reference')
        return proofs[i]
    with path.open(encoding='ascii') as source:
        for index,line in enumerate(source,1):
            try:
                op,*args=json.loads(line)
                if op=='v':
                    i,=args
                    need(type(i)==int,'variable')
                    values[index]=V(i)
                elif op=='make':
                    head,*xs=args
                    need(head in ('0','1','+','*','=','<','R','|','E','call'),'constructor')
                    values[index]=make(head,*map(ref,xs))
                elif op=='fn':
                    name,*xs=args
                    values[index]=fn(name,*map(ref,xs))
                elif op=='define':
                    name,nums,ps,ports,body=args
                    need(isinstance(name,str),'definition name')
                    define(name,tuple(map(ref,nums)),ps,tuple(map(ref,ports)),ref(body))
                elif op=='load':
                    name,=args
                    need(name in ('seed','grow','clip','compose','seal'),'template')
                    proofs[index]=load(root/name)
                elif op=='assume':
                    x,=args
                    proofs[index]=assume(ref(x))
                elif op=='discharge':
                    i,*xs=args
                    proofs[index]=discharge(cert(i),*map(ref,xs))
                elif op=='apply':
                    i,*js=args
                    proofs[index]=apply(cert(i),*map(cert,js))
                elif op=='specialize':
                    i,vs,ps=args
                    terms={ref(x):ref(y) for x,y in vs}
                    graphs={x:ref(y) for x,y in ps}
                    proofs[index]=specialize(cert(i),terms,graphs)
                elif op=='fold':
                    i,sym,target=args
                    proofs[index]=fold(cert(i),sym,ref(target))
                elif op=='open':
                    i,x=args
                    proofs[index]=open_forall(cert(i),ref(x))
                elif op=='export':
                    key,i,sym,nums,rename=args
                    need(key in ('S','G') and key not in results and sym not in symbols,'export name')
                    symbols.add(sym)
                    results[key]=publish(cert(i),sym,tuple(map(ref,nums)),dict(rename))
                else:raise ValueError('unknown command')
            except Exception as exc:
                raise ValueError(f'{path} record {index} ({line.strip()}) failed') from exc
    need(set(results)=={'S','G'},'missing schema')
    print('OK',index,'records,',len(proofs),'judgments,',len(definitions),'bounded definitions',flush=True)
    return results

if __name__=='__main__':
    ins,out=map(Path,sys.argv[1:])
    results=replay(ins,Path(__file__).parent/'certs')
    out.mkdir(parents=True,exist_ok=True)
    for letter,data in sorted(results.items()):
        (out/(letter+'.rule')).write_text(data,encoding='ascii')
        print(letter,len(data.splitlines()),'pattern instructions',flush=True)

"""Print a temporary instrumented checker, leaving the trusted sources alone."""
from pathlib import Path
import sys

source = Path(sys.argv[1]).read_text()

def before(marker, code):
    global source
    if source.count(marker) != 1:
        raise ValueError(f"checker changed at {marker!r}")
    source = source.replace(marker, code + "\n" + marker)

# Binary trace on descriptor 3. Every reference uses the checker's own U.
before("U make(char op", r"""
#include <cstdio>
FILE *trace=fdopen(3,"wb");
void emit(U word){
    check(trace && fwrite_unlocked(&word,sizeof(U),1,trace)==1,"write trace");
}
""")
before("    bucket=2*(nodes.size()-1);", "    emit(op);emit(x);emit(y);")
before("                result=goal;", "                emit(129);emit(v[0]);")
before("                next.swap(proof);", "                emit(128);emit(v.size());for(int n:v)emit(n);")
before("            proof.push_back(move(out));", r"""
            int arity=op=="and"||op=="cut" ? 2 :
                op=="or"||op=="ex"||op=="all"||op=="w"||op=="c" ? 1 : 0;
            emit(130+arity+(op=="ind"?4:op=="cut"?8:0));
            for(int i=0;i<arity;i++)emit(v.at(i));
            if(op=="ind")emit(get(1));
            if(op=="cut")emit(get(2));
            emit(out.size());
            if(!out.empty())check(fwrite_unlocked(out.data(),sizeof(U),out.size(),trace)==out.size(),"sequent");
""")
before('        cout<<"OK', '        check(fclose(trace)==0,"close trace");')
print(source)

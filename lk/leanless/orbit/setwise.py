"""Generate a separate set-sequent edition of the two checkers and
an untrusted converter from the stricter multiset certificate.

For this edition only, identity is general, contexts are sets, conjunction
takes the union, and disjunction may consume one or both disjuncts.
The input to the converter uses the multiset rules. Only the two output
checkers have authority to accept the result in the set calculus.
"""
from pathlib import Path
import sys
from leanless.orbit import redirect

SOURCE=Path(__file__).parent

def sub(s,old,new):
    if s.count(old)!=1:raise RuntimeError(('source mismatch',old))
    return s.replace(old,new)

def span(s,left,right,new):
    a=s.index(left)
    b=s.index(right,a+1)
    return s[:a]+new+s[b:]


def plain():
    s=(SOURCE/'linecheck.cpp').read_text()
    s=sub(s,'// Standalone one-sided LK checker.', '// Set-sequent one-sided LK checker.')
    s=sub(s,'check(atom(f),"atomic identity");','')
    s=span(s,'            }else if(op=="w"','            }else if(op=="or")','')
    s=sub(s,'take(out,a);take(out,b);out.push_back(yes(a,b));',r'''bool have=binary_search(out.begin(),out.end(),a);
                bool other=binary_search(out.begin(),out.end(),b);
                check(have||other,"missing disjunct");
                if(have)take(out,a);
                if(other&&a!=b)take(out,b);
                out.push_back(yes(a,b));''')
    s=sub(s,'''                if(op=="and"){
                    check(out==second,"conjunction context");out.push_back(both(a,b));
                }else out.insert(out.end(),second.begin(),second.end());''',
    '''                out.insert(out.end(),second.begin(),second.end());
                if(op=="and")out.push_back(both(a,b));''')
    s=sub(s,'sort(out.begin(),out.end());','sort(out.begin(),out.end());\n            out.erase(unique(out.begin(),out.end()),out.end());')
    return sub(s,'cout<<"OK  "','cout<<"OK SET  "')

def compact(folder):
    s=(folder/'recycle.cpp').read_text()
    s=sub(s,'require(literal(f),"atomic identity");','')
    s=span(s,'        }else if(op=="w"','        }else if(op=="cut")','')
    s=sub(s,'out=without(a[0],f);remove_one(out,g);out.push_back(either(f,g));',r'''out=proof(a[0]);
            size_t k=out.size();
            out.erase(remove_if(out.begin(),out.end(),[&](Id v){return v==f||v==g;}),out.end());
            require(out.size()!=k,"missing disjunct");
            out.push_back(either(f,g));''')
    s=sub(s,'require(out==without(a[1],g),"conjunction context");',r'''List other=without(a[1],g);
            out.insert(out.end(),other.begin(),other.end());''')
    s=sub(s,'sort(out.begin(),out.end());','sort(out.begin(),out.end());\n        out.erase(unique(out.begin(),out.end()),out.end());')
    return sub(s,'cout<<"OK  "','cout<<"OK SET  "')

# The optimizer carries a subset of the input sequent on every line.
# When a premise lacks its principal formula, that premise alone may
# subsume the intended conclusion. In that case redirect to this line.
START=r'''
        auto has=[&](int i,Id f){
            List s=proof(a[i]);
            return binary_search(s.begin(),s.end(),f);
        };
        int use=0;
        if(op=="c"||op=="w")use=a[0];
        else if(op=="and"||op=="cut"){
            Id f=F(a[2]),g=op=="cut"?-f:F(a[3]);
            if(!has(0,f))use=a[0];
            else if(!has(1,g))use=a[1];
        }else if(op=="or"){
            if(!has(0,F(a[1]))&&!has(0,F(a[2])))use=a[0];
        }else if(op=="ex"||op=="all"){
            if(!has(0,sub(F(a[2]),X(1),X(3))))use=a[0];
        }
        if(use)out=proof(use);
        else if(op=="id"){
'''

STATE=r'''
    deque<int> label;
    size_t shortened=0;
    void record(int ref){
        uint32_t pair[2]={uint32_t(steps+1-startstep),uint32_t(ref)};
        found.write((char*)pair,sizeof(pair));
        ++aliases;
    }
'''

def writer(folder):
    s=compact(folder)
    s=sub(s,'        if(op=="id"){',START)
    s=sub(s,'    void collect(Id& target){',redirect.CODE+STATE+'''    void collect(Id& target){
        restart();label.clear();''')
    s=sub(s,'        expr.push_back(result);','''        expr.push_back(result);
        if(label.size()<=size_t(result))label.resize(result+1);
        label[result]=declared();''')
    s=sub(s,'expr={0};offset=0;', 'expr={0};offset=0;label.clear();')
    s=sub(s,'        sequents.push_back(move(out));',r'''        if(use)record(use);
        else if(op!="id"&&out.size()==2&&out[0]==-out[1]&&size_t(out[1])<label.size()&&label[out[1]]){
            record((1<<30)|label[out[1]]);shortened++;
        }else reuse(out);
        sequents.push_back(move(out));''')
    s=sub(s,'argc==3||argc==4','argc==5')
    s=sub(s,'if(argc==4)checker.openPlan(argv[3]);','checker.dir=argv[4];checker.restart();checker.openPlan(argv[3]);')
    return sub(s,'cout<<"OK SET  "',r'''checker.found.close();require(checker.found.good(),"alias write");
        cerr<<"chunk "<<checker.chunk<<" substitutions "<<checker.aliases<<", general identities "<<checker.shortened<<endl;
        cout<<"analysis  "''')

def slicer():
    s=(SOURCE/'slice.cpp').read_text()
    return sub(s,'            need(ref&&ref<replacements.size());',r'''            if(ref&(1u<<30)){
                op=10; // general identity
                fields={int(ref^1u<<30)};
                fetch();
                replacements.push_back(0);
                return;
            }
            need(ref&&ref<replacements.size());''')

if __name__=='__main__':
    folder=Path(sys.argv[1])
    for key,body in [('setcheck',plain()),('setcompact',compact(folder)),('setwrite',writer(folder)),('setslice',slicer())]:
        (folder/(key+'.cpp')).write_text(body)
    (folder/'shrink.cpp').write_text((SOURCE/'shrink.cpp').read_text())

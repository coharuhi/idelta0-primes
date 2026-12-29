"""Generate a strict checker with optional exact syntax garbage collection.
A collection hints file supplies only the declaration numbers that later
lines can still reference. A miss rejects the stream. Every proof context
and the entire specified target stay live, including their subexpressions.
"""
from pathlib import Path
import pickle,sys

BITS=r"""
#include "compact.hpp"
struct Bits {
    inline static compact::Supports setpool;
    unsigned root=0;
    bool none()const{return root==0;}
    bool test(unsigned i)const{return setpool.has(root,i);}
    void set(unsigned i){root=setpool.bit(i);}
    void reset(unsigned i){root=setpool.combine(root,setpool.bit(i),12,true);}
    Bits operator|(Bits b)const{return Bits{setpool.combine(root,b.root)};}
};
"""
GC=r"""
    // Declarations have immutable global numbers. A new segment starts
    // after 'offset'. An older declaration must be in the retained map.
    size_t offset=0, nextCut=0;
    unordered_map<Id,Id> retained;
    ifstream plan;
    size_t declared()const{return offset+expr.size()-1;}
    void hint(){
        if(!(plan>>nextCut)){
            require(plan.eof(),"malformed collection hint");
            nextCut=0;
        }
    }
    void openPlan(const string& path){
        plan.open(path);
        require(plan.is_open(),"cannot open collection hints");
        hint();
    }
    Id lookup(int ref)const{
        require(ref!=0 && ref!=INT32_MIN,"syntax reference");
        size_t k=abs(ref);
        require(k<=declared(),"syntax reference");
        Id e=k<=offset?retained.at(k):expr.at(k-offset);
        require(ref>0||formula(e),"negative term reference");
        return ref>0?e:-e;
    }
    void collect(Id& target){
        unordered_map<Id,Id> live;
        int n,k;
        require(bool(plan>>n) && n>=0,"missing length");
        for(int i=0;i<n;i++){
            require(bool(plan>>k) && k>0,"invalid retained declaration");
            live.emplace(k,lookup(k));
        }
        // All edges point back to lower object numbers. Mark reachability
        // in descending order. The new ids are strictly increasing on live
        // positive ids. Their signed extensions preserve sequent ordering.
        vector<Id> to(objects.size());
        auto mark=[&](Id f){to.at(abs(f))=1;};
        mark(zero);mark(one);mark(target);
        for(Id f:sequents.entries)mark(f);
        for(auto [i,f]:live)mark(f);
        for(size_t j=objects.size()-1;j;j--)if(to[j]){
            auto &o=objects[j];
            if(o.op!='v'&&o.op!='0'&&o.op!='1'){mark(o.a);mark(o.b);}
        }
        Id total=0;
        auto mapid=[&](Id f){
            Id k=to.at(abs(f));
            require(k>0,"unmarked reference");
            return f>0?k:-k;
        };
        fill(substitutions.begin(),substitutions.end(),Sub{});
        fill(heads.begin(),heads.end(),0);
        Bits::setpool=compact::Supports{};
        for(size_t j=1;j<objects.size();j++)if(to[j]){
            Expr obj=objects[j];
            obj.vars={};
            if(obj.op=='v')obj.vars.set(obj.a);
            else if(obj.op!='0'&&obj.op!='1'){
                obj.a=mapid(obj.a);obj.b=mapid(obj.b);
                obj.vars=fv(obj.b);
                if(obj.op=='E')obj.vars.reset(node(obj.a).a);
                else obj.vars=obj.vars|fv(obj.a);
            }
            Id dest=to[j]=++total;
            objects[dest]=obj;
            Id &head=heads[Hash{}({obj.op,obj.a,obj.b})&mask];
            nextKey[dest]=head;head=dest;
        }
        objects.resize(total+1);nextKey.resize(total+1);
        zero=mapid(zero);one=mapid(one);target=mapid(target);
        for(Id &f:sequents.entries)f=mapid(f);
        for(auto &[i,f]:live)f=mapid(f);
        retained=move(live);
        offset=declared();expr={0};
        cerr<<"collection "<<steps<<" steps, "<<total<<" live objects, "
            <<retained.size()<<" accessible declarations"<<endl;
        hint();
    }
"""


def checker(out):
    s=(out/'strict.cpp').read_text()
    s=s[:s.index('// Intern immutable')]+BITS+s[s.index('void require'):]
    s=s[:s.index('            cerr<<objects.size()')]+'''            cerr<<objects.size()<<" expressions, supports "<<Bits::setpool.pool.all.size<<endl;
'''+s[s.index('        }\n        return int(objects.size()-1);'):]
    s=s[:s.index('    Id lookup(int ref)')]+GC+s[s.index('    Id F(int ref)'):]
    s=s.replace('}else inference(row);','''}else {
                    inference(row);
                    if(row.op=="keep" && nextCut && nextCut==declared())collect(target);
                }''')
    s=s.replace('require(argc==3,','require(argc==3||argc==4,').replace('usage: strict goal proof','usage: strict goal proof [live]')
    s=s.replace('        checker.read(argv[2],target);','''        if(argc==4)checker.openPlan(argv[3]);
        checker.read(argv[2],target);''').replace('checker.expr.size()-1','checker.declared()')
    s=s.replace('        expr={0};','        expr={0};offset=0;retained.clear();')
    (out/'recycle.cpp').write_text(s)


def hints(folder,n):
    for i in range(1,n+1):
        block=folder/str(i)
        with (block/'support.pkl').open('rb') as f:meta=pickle.load(f)
        ids=set(meta['saved'])
        for row in (block/'links.txt').open():
            if row.startswith('graph '):ids.add(abs(int(row.split()[2])))
        print(meta['syntax'],len(ids),*sorted(ids))


if __name__=='__main__':
    if len(sys.argv)==2:checker(Path(sys.argv[1]))
    else:hints(Path(sys.argv[1]),int(sys.argv[2]))

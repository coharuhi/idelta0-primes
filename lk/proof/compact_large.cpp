// Untrusted LK writer utility. Intern syntax and inferences, prune unused lines,
// and regenerate keep lists. The Python verifier checks the entire result.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <iostream>
#include <fstream>
#include <map>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
struct Op { const char *name; int proofs, literal, count; };
const Op ops[] = {
 {"0",0,0,0},{"1",0,0,0},{"v",0,1,1},{"+",0,0,2},{"*",0,0,2},
 {"=",0,0,2},{"<",0,0,2},{"R",0,0,2},{"S",0,0,10},{"G",0,0,10},
 {"|",0,0,2},{"E",0,0,2},
 {"id",0,0,1},{"refl",0,0,1},{"eq",0,0,4},{"pa",0,1,4},{"ind",0,0,2},
 {"sum",0,0,9},{"wide",0,0,9},{"w",1,0,2},{"c",1,0,2},{"or",1,0,3},
 {"ex",1,0,4},{"all",1,0,4},{"and",2,0,4},{"cut",2,0,3}
};
struct Pool {
    vector<int> words,offsets{0},slots;
    Pool(int k):slots(1u<<k){}
    const int *at(int id) const {return words.data()+offsets[id];}
    int size() const {return offsets.size()-1;}
    int find_slot(const int *a,int len) const {
        uint64_t h=0xbf58476d1ce4e5b9ull;
        for(int j=0;j<len;++j)h=(h^(unsigned)a[j])*0x9e3779b97f4a7c15ull;
        size_t mask=slots.size()-1,i=(h^(h>>32))&mask;
        while(slots[i] && !equal(a,a+len,at(slots[i])))i=(i+1)&mask;
        return i;
    }
    int intern(int *a,int len){
        if(offsets.size()*4>slots.size()*3){
            slots.assign(slots.size()*2,0);
            for(int id=1;id<=size();++id){
                auto p=at(id);
                slots[find_slot(p,1+ops[*p].count)]=id;
            }
        }
        auto &slot=slots[find_slot(a,len)];
        if(!slot){
            offsets.push_back(words.size());
            words.insert(words.end(),a,a+len);
            slot=size();
        }
        return slot;
    }
    void release(){vector<int>().swap(slots);}
};
int deref(const vector<int>& a,int i){
    if(!i)throw runtime_error("null reference");
    return i>0?a.at(i):-a.at(-i);
}
int main(int argc,char **argv){
    if(argc<3 || string(argv[1])==argv[2])throw runtime_error("input output [prefix]");
    bool prefix=argc>3 && string(argv[3])=="prefix";
    ios::sync_with_stdio(false);
    if(!freopen(argv[2],"w",stdout))throw runtime_error("file");
    map<string,int> tags;
    for(int i=0;i<int(size(ops));++i)tags.emplace(ops[i].name,i);
    Pool terms(20),proofs(22);
    int top=0,original=0;
    // A final optional tail starts with the roots of preceding proof streams.
    // Syntax indices are local to each source. Only ordinary LK is emitted.
    vector<int> roots{0};
    int count_files=prefix?0:argc-3;
    for(int file=0;file<=count_files;++file){
        bool tail=file==count_files;
        ifstream input(tail?argv[1]:argv[file+3]);
        if(!input)throw runtime_error("missing derivation");
        vector<int> syntax{0},refs{0};
        if(tail)refs=roots;
        top=0;
        string row;
        while(getline(input,row)){
            string label=row.substr(0,row.find(' '));
            const char *q=row.c_str()+label.size();
            auto next=[&](){
                char *r;
                long i=strtol(q,&r,10);
                if(q==r)throw runtime_error("missing token");
                q=r;return int(i);
            };
            if(label=="keep"){
                vector<int> kept{0};
                while(*q)kept.push_back(refs.at(next()));
                if(prefix && kept.size()==2){top=kept[1];break;}
                refs.swap(kept);
                continue;
            }
            if(label=="end"){if(!prefix)top=refs.at(next());break;}
            int tag=tags.at(label),buf[11]={tag};
            auto op=ops[tag];
            for(int j=0;j<op.count;++j){
                int a=next();
                if(j<op.proofs)a=refs.at(a);
                else if(j>=op.proofs+op.literal)a=deref(syntax,a);
                buf[1+j]=a;
            }
            if(*q)throw runtime_error("extra token");
            if(tag<12)syntax.push_back(terms.intern(buf,1+op.count));
            else {refs.push_back(proofs.intern(buf,1+op.count));original++;}
        }
        if(!top)throw runtime_error("no final inference");
        if(!tail){
            roots.push_back(top);
            cerr<<argv[file+3]<<": "<<original<<" inferences so far\n";
        }
    }
    terms.release();proofs.release();
    // Last uses in the reachable graph. Zero denotes unreachable.
    vector<int> last(proofs.size()+1),ids(last.size()),terms_out(terms.size()+1);
    last[top]=top+1;
    for(int i=top;i>0;--i)if(last[i]){
        auto p=proofs.at(i);auto op=ops[*p];
        for(int j=1;j<=op.proofs;++j)last[p[j]]=max(i,last[p[j]]);
        for(int j=op.proofs+op.literal+1;j<=op.count;++j)terms_out[abs(p[j])]=1;
    }
    for(int i=terms.size();i>0;--i)if(terms_out[i]){
        auto p=terms.at(i);auto op=ops[*p];
        for(int j=op.literal+1;j<=op.count;++j)terms_out[abs(p[j])]=1;
    }
    int nodes=0;
    for(int i=1;i<=terms.size();++i)if(terms_out[i]){
        auto p=terms.at(i);auto op=ops[*p];
        terms_out[i]=++nodes;
        cout<<op.name;
        for(int j=1;j<=op.count;++j)cout<<' '<<(j<=op.literal?p[j]:deref(terms_out,p[j]));
        cout<<'\n';
    }
    vector<int> active;
    int count=0,tick=0;
    for(int i=1;i<=top;++i)if(last[i]){
        if(tick==150000){
            tick=0;
            cout<<"keep";
            int live=0;
            for(int j:active)if(last[j]>=i){
                cout<<' '<<ids[j];
                active[live++]=j;ids[j]=live;
            }
            active.resize(live);
            cout<<'\n';
        }
        auto p=proofs.at(i);auto op=ops[*p];
        cout<<op.name;
        for(int j=1;j<=op.count;++j)
            cout<<' '<<(j<=op.proofs?ids[p[j]]:j<=op.proofs+op.literal?p[j]:deref(terms_out,p[j]));
        cout<<'\n';active.push_back(i);ids[i]=active.size();++count;++tick;
    }
    cout<<"end "<<ids[top]<<'\n';
    cerr<<original<<" input inferences, "<<count<<" reachable shared, "<<nodes<<" declarations\n";
}

// Explore sharing among real summation instances. No proof instructions are inferred here.
// Usage: c++ -std=c++17 -O3 leanless/tags.cpp -o certs/tags && certs/tags certs/wphp.lk
#include <algorithm>
#include <array>
#include <bitset>
#include <cstdio>
#include <cstdint>
#include <cstdlib>
#include <deque>
#include <cstring>
#include <iostream>
#include <map>
#include <stdexcept>
#include <unordered_map>
#include <unordered_set>
#include <vector>
using namespace std;
using mask=bitset<4096>;
struct Syntax {
    int a,b,id;
    char op;
    unsigned char depth,wide;
};
using Ten=array<int,10>;
struct Hasher {
    size_t operator()(const vector<int> &xs)const noexcept{
        size_t z=97;
        for(auto x:xs)z=(z^uint32_t(x))*1099511628211ULL;
        return z;
    }
};
static vector<Syntax> n(1);
static vector<Ten> extra;
static deque<mask> masks(1);
static unordered_map<size_t,int> maskid;
static int mid(const mask& s){
    if(s.none())return 0;
    auto h=hash<mask>{}(s);
    for(;;h++){
        auto r=maskid.emplace(h,masks.size());
        if(r.second){masks.push_back(s);return r.first->second;}
        if(masks[r.first->second]==s)return r.first->second;
    }
}
static mask freeof(int i){return masks[n.at(abs(i)).id];}
struct Group {
    int calls=0,all=0;
    int dep=0,wdep=0;
    char op;
    vector<int> forms;
};
static vector<pair<char,Ten>> statements;
static unordered_map<vector<int>,int,Hasher> structure;
static unordered_map<uint64_t,int> signature;
static map<vector<int>,Group> groups;
static int shape(int x,mask bound){
    if(x<0)return -shape(-x,bound);
    const auto &v=n.at(x);
    bound &= masks[v.id];
    char c=v.op;
    if((c=='v'||c=='+'||c=='*'||c=='0'||c=='1')&&bound.none())return 1;
    auto key=(uint64_t(x)<<32)|uint32_t(mid(bound));
    auto hit=signature.find(key);
    if(hit!=signature.end())return hit->second;
    vector<int> k={int(c)};
    if(c=='v')k.push_back(v.a);
    else if(c=='E'){
        k.push_back(n.at(v.a).a);
        k.push_back(shape(v.b,bound|freeof(v.a)));
    }else if(c=='G'||c=='S'){
        auto &e=extra.at(v.a);
        for(int i=0;i<7;i++)k.push_back(shape(e[i],bound));
        k.push_back(n.at(e[7]).a);
        k.push_back(n.at(e[8]).a);
        k.push_back(shape(e[9],bound|freeof(e[7])|freeof(e[8])));
    }else{
        k.push_back(shape(v.a,bound));
        k.push_back(shape(v.b,bound));
    }
    int id=structure.emplace(move(k),structure.size()+2).first->second;
    signature.emplace(key,id);
    return id;
}
static void analyze(char c,const Ten &s,bool call){
    auto &formula=n.at(abs(s[9]));
    auto args=freeof(s[7])|freeof(s[8]);
    vector<int> key{c,n.at(s[7]).a,n.at(s[8]).a,shape(s[9],args)};
    auto &g=groups[key];
    g.op=c;g.dep=formula.depth+1;g.wdep=formula.wide+(c=='G');
    g.calls+=call;g.all+=!call;g.forms.push_back(abs(s[9]));
}
// Count the minimum number of scalar holes if a column may be shared only
// when all instances put the same term at both occurrences.
struct Columns{
    unordered_set<vector<int>,Hasher> holes;
    unordered_set<vector<int>,Hasher> checked;
    size_t cells=0;
    void walk(vector<int> ids,mask bound){
        auto &v=n.at(ids[0]);
        char c=v.op;
        if((c=='v'||c=='0'||c=='1'||c=='*'||c=='+')&&(freeof(ids[0])&bound).none()){
            holes.insert(move(ids));return;
        }
        // Cache the vector of actual subterms and the corresponding active binders.
        mask active;
        for(int x:ids)active|=freeof(x);
        bound &=active;
        ids.push_back(-1-mid(bound));
        if(!checked.insert(ids).second)return;
        ids.pop_back();
        cells+=ids.size();
        if(c=='v')return;
        auto inner=[&](int arg,mask ctx){
            vector<int> next;
            next.reserve(ids.size());
            for(int x:ids){
                auto &r=n.at(x);
                if(c!=r.op)throw runtime_error("shape mismatch");
                int ch=arg<0?(arg==-2?r.a:r.b):extra.at(r.a)[arg];
                next.push_back(abs(ch));
            }
            walk(move(next),ctx);
        };
        if(c=='E')inner(-1,bound|freeof(v.a));
        else if(c=='G'||c=='S'){
            auto &e=extra.at(v.a);
            for(int j=0;j<7;j++)inner(j,bound);
            inner(9,bound|freeof(e[7])|freeof(e[8]));
        }else{inner(-2,bound);inner(-1,bound);}
    }
};
static int readnum(char*&p){
    while(*p==' ')++p;
    int s=1,x=0;
    if(*p=='-'){s=-1;p++;}
    if(*p<'0'||*p>'9')throw runtime_error("number");
    while(*p>='0'&&*p<='9')x=10*x+*p++-'0';
    return s*x;
}
static void loadfile(const char* name){
    FILE *f=fopen(name,"r");
    if(!f)throw runtime_error("missing input");
    char *line=nullptr;
    size_t bytes=0;
    while(getline(&line,&bytes,f)>=0){
        char op=*line,*p=line+1;
        if(!strncmp(line,"sum ",4)||!strncmp(line,"wide ",5)){
            p=line+(op=='s'?4:5);
            Ten e{};
            for(int i=0;i<9;i++)e[i+(i>5)]=readnum(p);
            statements.emplace_back(op=='s'?'S':'G',e);
            continue;
        }
        if(!strchr("v01+*R=<E|GS",op))continue;
        Syntax r{};r.op=op;
        if(op=='v'){
            r.a=readnum(p);
            r.id=mid(mask().set(r.a));
        }else if(op=='S'||op=='G'){
            Ten e;
            for(auto&x:e)x=readnum(p);
            r.a=extra.size();extra.push_back(e);
            auto bits=freeof(e[9])&~(freeof(e[7])|freeof(e[8]));
            for(int j=0;j<7;j++)bits|=freeof(e[j]);
            r.id=mid(bits);
            r.depth=1+n.at(abs(e[9])).depth;
            r.wide=(op=='G')+n.at(abs(e[9])).wide;
        }else if(op!='0'&&op!='1'){
            r.a=readnum(p);r.b=readnum(p);
            auto a=freeof(r.a),b=freeof(r.b);
            r.id=mid(op=='E'?b&~a:b|a);
            r.depth=max(n.at(abs(r.a)).depth,n.at(abs(r.b)).depth);
            r.wide=max(n.at(abs(r.a)).wide,n.at(abs(r.b)).wide);
        }
        n.push_back(r);
    }
    free(line);fclose(f);
}
int main(int argc,char**argv){
    if(argc!=2)return 2;
    loadfile(argv[1]);
    cout<<"syntax "<<n.size()-1<<" masks "<<masks.size()<<" uses "<<statements.size()<<" graphs "<<extra.size()<<endl;
    for(auto &entry:statements)analyze(entry.first,entry.second,true);
    for(auto &v:n)if(v.op=='S'||v.op=='G')analyze(v.op,extra.at(v.a),false);
    cout<<"shapes "<<groups.size()<<" outlines "<<structure.size()<<" cache "<<signature.size()<<endl;
    struct Summary{int tags=0,unused=0,calls=0,graphs=0,arity=0,weights=0;long long cells=0;};
    map<vector<int>,Summary> stats;
    for(auto &[key,g]:groups){
        auto &r=stats[{g.dep,g.wdep,g.op}];
        r.tags++;r.unused+=!g.calls;r.calls+=g.calls;r.graphs+=g.all;
        auto &a=g.forms;
        sort(a.begin(),a.end());a.erase(unique(a.begin(),a.end()),a.end());
        r.weights+=a.size();
        Columns z;z.walk(a,mask().set(key[1]).set(key[2]));
        r.arity=max(r.arity,int(z.holes.size()));r.cells+=z.cells;
    }
    for(auto &[k,s]:stats)
        cout<<char(k[2])<<" depth "<<k[0]<<" wide "<<k[1]<<" tags "<<s.tags<<" unused "<<s.unused
            <<" calls "<<s.calls<<" graphs "<<s.graphs<<" forms "<<s.weights<<" maxslots "<<s.arity
            <<" cells "<<s.cells<<endl;
}

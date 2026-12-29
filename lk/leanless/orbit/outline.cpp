// Untrusted writer pass. Read the underlying proof syntax, factor each
// family of bounded predicates as a template with arithmetic arguments,
// and write the back references for the literal proof layers.
#include "../compact.hpp"
#include <iostream>
#include <fstream>
#include <map>
#include <set>
#include <unordered_map>
#include <unordered_set>
#include <tuple>
#include <cstdio>
#include <cassert>
#include <sys/resource.h>
using namespace std;
using namespace compact;
using vec=vector<int>;
using Key=array<int,3>;
struct Hash{
    size_t operator()(const vec&v)const{
        size_t z=97;
        for(int x:v)z=(z^U(x))*1099511628211ULL;
        return z;
    }
};
static Supports sets;
struct Node {int a,b; U mask; unsigned short depth; char op;};
static vector<Node> nodes(1);
static vector<vec> inner;
static unordered_map<Wide,int> shapeMemo;
static unordered_map<vec,int,Hash> shapes;
static U fv(int x){return nodes.at(abs(x)).mask;}
static U meet(U a,U b){return a==b?a:(!a||!b)?0:sets.combine(a,sets.combine(a,b,11,true),11,true);}
static U join(U a,U b){return sets.combine(a,b);}
static bool term(char c){return c=='v'||c=='0'||c=='1'||c=='*'||c=='+';}
static int shape(int x,U ctx){
    if(x<0)return -shape(-x,ctx);
    auto r=nodes.at(x); char c=r.op;
    ctx=meet(ctx,r.mask);
    if(term(c)&&!ctx)return 1;
    auto key=fields(x,ctx);
    auto it=shapeMemo.find(key);
    if(it!=shapeMemo.end())return it->second;
    vec v={c};
    if(c=='v')v.push_back(x);
    else if(c=='E'){
        v.push_back(r.a);
        v.push_back(shape(r.b,join(ctx,fv(r.a))));
    }else if(c=='G'||c=='S'){
        auto &args=inner.at(r.a);assert(args.size()>=8);
        v.push_back(args[0]);
        for(unsigned j=1;j<args.size();j++)v.push_back(shape(args[j],ctx));
    }else{
        v.push_back(shape(r.a,ctx));v.push_back(shape(r.b,ctx));
    }
    int id=shapes.emplace(move(v),shapes.size()+2).first->second;
    return shapeMemo[key]=id;
}
using At=pair<Wide,vec>;
struct Layer{
    vector<At> calls,graphs;
    vector<vec> eqs;
    set<int> need;
    ofstream out;
    int count=0;
    void require(int id){
        auto r=nodes.at(id);
        assert(term(r.op));
        if(!need.insert(id).second)return;
        if(r.op=='+'||r.op=='*'){require(r.a);require(r.b);}
    }
    void emit(const string&op,const vec&xs){
        out<<op;
        for(int t:xs)out<<' '<<t;
        out<<'\n';
    }
};
static map<pair<int,char>,Layer> layers;
struct Template {
    Layer& layer;
    unordered_map<vec,int,Hash> memo;
    unordered_map<vec,int,Hash> holes;
    int walk(vec ids,U ctx){
        if(ids[0]<0){
            for(int &x:ids){assert(x<0);x=-x;}
            return -walk(move(ids),ctx);
        }
        auto v=nodes.at(ids[0]);char c=v.op;
        ctx=meet(v.mask,ctx);
        bool fixed=false,slot=false;
        if(term(c)&&!ctx){
            fixed=!v.mask&&all_of(ids.begin(),ids.end(),[&](int i){return i==ids[0];});
            slot=!fixed&&((c!='+'&&c!='*')||any_of(ids.begin(),ids.end(),[&](int i){return nodes.at(i).op!=c;}));
        }
        if(fixed||c=='v'&&!slot){
            int head=ids[0];
            ids.resize(1);ids[0]=head;
        }
        ids.push_back(-1-int(ctx));
        auto found=memo.find(ids);
        if(found!=memo.end())return found->second;
        auto child=[&](int j,U context){
            vec a;a.reserve(ids.size()-1);
            for(unsigned k=0;k+1<ids.size();k++){
                auto r=nodes.at(ids[k]);assert(r.op==c);
                a.push_back(j<0?(j==-1?r.a:r.b):inner.at(r.a).at(j));
            }
            return walk(move(a),context);
        };
        if(slot){
            int id=holes.emplace(vec(ids.begin(),ids.end()-1),holes.size()).first->second;
            layer.emit("slot",{id});
        }else if(fixed||c=='v'){
            layer.require(ids[0]);layer.emit(fixed?"fixed":"v",{ids[0]});
        }else if(c=='E'){
            layer.require(v.a);int b=child(-2,join(ctx,fv(v.a)));
            layer.emit("E",{v.a,b});
        }else if(c=='S'||c=='G'){
            auto &w=inner.at(v.a);
            vec a={w[0]};
            for(unsigned j=1;j<w.size();j++)a.push_back(child(j,ctx));
            layer.emit("S",a);
        }else{
            int a=child(-1,ctx),b=child(-2,ctx);
            layer.emit(string(1,c),{a,b});
        }
        return memo[move(ids)]=++layer.count;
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
    nodes.reserve(11000000);
    FILE *f=fopen(name,"r");
    if(!f)throw runtime_error("missing input");
    char *line=nullptr;
    size_t bytes=0;
    Wide offset=0;
    for(;;){
        auto n=getline(&line,&bytes,f);
        if(n<0)break;
        auto here=offset;
        offset+=n;
        char op=*line,*p=line+1;
        if(!strncmp(line,"sum ",4)||!strncmp(line,"wide ",5)){
            p=line+(op=='s'?4:5);
            vec a(9);for(int&x:a)x=readnum(p);
            layers[{1+nodes.at(abs(a.back())).depth,op=='s'?'s':'g'}].calls.emplace_back(here,a);
            continue;
        }
        if(!strncmp(line,"eq ",3)){
            p=line+3;vec a(4);for(int &x:a)x=readnum(p);
            auto nd=nodes.at(abs(a.back()));
            if(nd.op=='S'||nd.op=='G')layers[{nd.depth,nd.op=='S'?'s':'g'}].eqs.push_back(a);
            continue;
        }
        if(!strchr("v01+*R=<E|GS",op))continue;
        Node r{};r.op=op;
        if(op=='v'){
            r.a=readnum(p);r.mask=sets.bit(r.a);
        }else if(op=='S'||op=='G'){
            vec a(10);for(int &x:a)x=readnum(p);
            r.a=inner.size();inner.emplace_back();
            r.mask=sets.combine(fv(a[9]),join(fv(a[7]),fv(a[8])),11,true);
            for(int j=0;j<7;j++)r.mask=join(r.mask,fv(a[j]));
            r.depth=1+nodes.at(abs(a[9])).depth;
            layers[{r.depth,op=='S'?'s':'g'}].graphs.emplace_back(nodes.size(),a);
        }else if(op!='0'&&op!='1'){
            r.a=readnum(p);r.b=readnum(p);
            r.mask=op=='E'?sets.combine(fv(r.b),fv(r.a),11,true):join(fv(r.a),fv(r.b));
            r.depth=max(nodes.at(abs(r.a)).depth,nodes.at(abs(r.b)).depth);
        }
        nodes.push_back(r);
    }
    if(ferror(f))throw runtime_error("input error");
    free(line);fclose(f);
}
static void mem(){
    rusage data{};
    getrusage(RUSAGE_SELF,&data);
    cout<<" max "<<data.ru_maxrss/1024<<" MiB"<<endl;
}
static Key entry_key(const vec&v){return {v[v.size()-3],v[v.size()-2],v.back()};}
int main(int argc,char**argv){
    if(argc!=3)return 2;
    loadfile(argv[1]);
    cout<<"syntax "<<nodes.size()<<" mask nodes "<<sets.pool.all.size;mem();
    string dir=string(argv[2])+"/";
    ofstream plan(dir+"plan.txt");
    int first=0,index=0;
    for(auto &[key,g]:layers){
        ++index;
        cout<<"level "<<index<<" type "<<key.first<<key.second<<" laws "<<g.calls.size()<<" graphs "<<g.graphs.size()<<" eq "<<g.eqs.size()<<flush;
        ofstream &o=g.out;
        o.open(dir+"level"+to_string(index)+".txt");
        o<<key.second<<'\n';
        map<Key,int> groups;
        vector<pair<Key,vector<int>>> rows;
        auto inspect=[&](const At&at){
            auto [i,j,f]=entry_key(at.second);
            Key k{i,j,shape(f,join(fv(i),fv(j)))};
            int num=groups.emplace(k,rows.size()).first->second;
            if(int(rows.size())==num)rows.emplace_back(k,vec{});
            rows[num].second.push_back(f);
            for(unsigned q=0;q<at.second.size()-1;q++)g.require(at.second[q]);
        };
        for(auto&x:g.calls)inspect(x);
        for(auto&x:g.graphs)inspect(x);
        for(auto&v:g.eqs)for(int j=0;j<3;j++)g.require(v[j]);
        shapeMemo.clear();shapes.clear();
        map<Key,vec> labels;
        int num=0,slots=0;
        for(auto &[abc,ids]:rows){
            auto [i,j,h]=abc;
            sort(ids.begin(),ids.end());ids.erase(unique(ids.begin(),ids.end()),ids.end());
            Template t{g};
            int root=t.walk(ids,join(fv(i),fv(j)));
            slots=max(slots,int(t.holes.size()));
            g.emit("program",{i,j,root,int(t.holes.size())});
            vector<const vec*> columns(t.holes.size());
            for(auto&[vals,k]:t.holes)columns[k]=&vals;
            for(unsigned r=0;r<ids.size();r++){
                vec a{num};
                for(auto col:columns){
                    int q=col->at(r);a.push_back(q);g.require(q);
                }
                labels[{i,j,ids[r]}]=move(a);
            }
            num++;
        }
        for(auto&[k,v]:labels){
            o<<"entry "<<k[0]<<' '<<k[1]<<' '<<k[2];
            for(int t:v)o<<' '<<t;
            o<<'\n';
        }
        for(auto&[offset,v]:g.calls){
            o<<"call "<<offset;
            for(int t:v)o<<' '<<t;
            o<<'\n';
        }
        for(auto&[id,v]:g.graphs){
            o<<"graph "<<id;
            for(int t:v)o<<' '<<t;
            o<<'\n';
            auto &args=inner.at(nodes.at(id).a);
            auto &code=labels.at(entry_key(v));
            args.push_back(first+code[0]);
            args.insert(args.end(),v.begin(),v.begin()+7);
            args.insert(args.end(),code.begin()+1,code.end());
        }
        for(auto&v:g.eqs)g.emit("eq",v);
        for(auto x:g.need){
            auto r=nodes.at(x);
            o<<"source "<<x<<' '<<r.op;
            if(r.op=='v')o<<' '<<r.a;
            if(r.op=='+'||r.op=='*')o<<' '<<r.a<<' '<<r.b;
            o<<'\n';
        }
        o.close();if(!o)throw runtime_error("write error");
        plan<<key.second<<' '<<num<<' '<<slots<<endl;
        cout<<" tags "<<num<<" slots "<<slots<<" forms "<<labels.size()<<" program nodes "<<g.count;mem();
        first+=num;
        g.need.clear();
    }
}

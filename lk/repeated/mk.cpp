// Writer only. Resolve references in a finite collection of LK fragments.
// A snapshot is just a list of syntax and proof addresses.
#include <array>
#include <cstdio>
#include <fstream>
#include <iostream>
#include <map>
#include <vector>
#include <string>
#include <algorithm>
#include <stdexcept>
using namespace std;
static_assert(sizeof(int)==4);

int argument(istream& src){
    int x;
    if(!(src>>x) || x<=-200000 || x>=200000)
        throw runtime_error("missing or invalid register");
    return x;
}

struct Reg { int n=0; bool proof=false; };
using Bank=vector<Reg>;
struct Op {string name; int literal; int fields; bool proof;};
const vector<Op> ops={
    {"0",0,0,false},{"1",0,0,false},{"v",1,1,false},{"+",0,2,false},{"*",0,2,false},
    {"<",0,2,false},{"=",0,2,false},{"R",0,2,false},{"|",0,2,false},{"E",0,2,false},
    {"id",0,1,true},{"eq",0,4,true},{"pa",1,4,true},{"ind",0,2,true},{"refl",0,1,true},
    {"or",0,3,true},{"w",0,2,true},{"c",0,2,true},{"ex",0,4,true},{"all",0,4,true},
    {"and",0,4,true},{"cut",0,3,true},
    {"arg",0,1,false},{"input",0,1,false},{"take",0,2,false}};
struct Cmd {int op=0;array<int,4> refs{};};
struct Block {vector<Cmd> code;vector<int> exports;};
struct Emit {
    vector<int> data;
    void flush(){
        if(fwrite(data.data(),sizeof(int),data.size(),stdout)!=data.size())throw runtime_error("output");
        data.clear();
    }
    void put(int i){
        data.push_back(i);
        if(data.size()>=65536)flush();
    }
};
struct Writer {
    Emit dst;
    int syntax=0,steps=0,n=0;
    Bank common{Reg{}},powers;
    vector<Bank*> live;
    map<string,Block> library;
    Reg one,h,K;
    long long total=0,terms=0,layers=0;
    vector<Cmd> commands(istream& src,int m){
        if(m<0 || m>=100000)throw runtime_error("invalid block length");
        vector<Cmd> rows(m);
        for(auto& row:rows){
            string s;
            src>>s;
            auto p=find_if(ops.begin(),ops.end(),[&](const Op& code){return code.name==s;});
            if(p==ops.end())throw runtime_error("unknown instruction "+s);
            row.op=p-ops.begin();
            for(int j=0;j<p->fields;++j)row.refs[j]=argument(src);
        }
        return rows;
    }
    Reg write(int tag,const int* a){
        const auto& op=ops[tag];
        dst.put(tag);
        for(int i=0;i<op.fields;++i)dst.put(a[i]);
        if(op.proof){total++;return {++steps,true};}
        terms++;return {++syntax,false};
    }
    Reg product(Reg a,Reg b){
        int args[]={a.n,b.n};
        return write(4,args);
    }
    void load(istream& input,int depth){
        int k;
        if(!(input>>n>>k) || n<0 || n>=100000)throw runtime_error("invalid header");
        auto raw=commands(input,k);
        for(auto row:raw){
            auto& op=ops[row.op];
            if(row.op>=22)throw runtime_error("missing input in common prefix");
            for(int j=op.literal;j<op.fields;++j){
                int& arg=row.refs[j];
                arg=common.at(abs(arg)).n*(arg<0?-1:1);
            }
            auto r=write(row.op,row.refs.data());
            if(row.op==1)one=r;
            if(row.op==2 && row.refs[0]==480)h=r;
            if(row.op==2 && row.refs[0]==534)K=r;
            common.push_back(r);
        }
        for(int i=0;i<5;++i){
            string name;
            if(!(input>>name>>k))throw runtime_error("missing block");
            Block& block=library[name];
            block.code=commands(input,k);
            block.exports.resize(n+2);
            for(auto& id:block.exports)id=argument(input);
            if(!input)throw runtime_error("truncated fragment");
        }
        string extra;
        if(input>>extra)throw runtime_error("trailing program data");
        powers.push_back(h);
        for(int j=0;j<depth;++j)powers.push_back(product(powers.back(),powers.back()));
    }
    struct State {Bank ports;Reg proof;};
    State use(const string& label, const Bank& scalars={}, const vector<const Bank*>& ports={}, Reg a={},Reg b={}){
        const auto& blk=library.at(label);
        Bank local(1);
        local.reserve(blk.code.size()+1);
        auto resolve=[&](int i){
            Reg q=abs(i)>100000?local.at(abs(i)-100000):common.at(abs(i));
            if(i<0)q.n=-q.n;
            return q;
        };
        for(auto row:blk.code){
            const auto& op=ops[row.op];
            auto& args=row.refs;
            Reg result;
            if(row.op==22)result=scalars.at(args[0]);
            else if(row.op==23)result=args[0]==1?a:b;
            else if(row.op==24)result=ports.at(args[0]-1)->at(args[1]);
            else{
                for(int j=op.literal;j<op.fields;++j)args[j]=resolve(args[j]).n;
                result=write(row.op,args.data());
            }
            if(!result.n)throw runtime_error("missing fragment input");
            local.push_back(result);
        }
        State out;
        out.proof=resolve(blk.exports[0]);
        for(int j=2;j<int(blk.exports.size());++j)out.ports.push_back(resolve(blk.exports[j]));
        return out;
    }
    void collect(){
        // Compact both tables. In the plain-text renderer only proof
        // addresses are renumbered, exactly as with a standard keep.
        vector<int> p(steps+1),t(syntax+1),pp,tt;
        auto update=[&](Bank& b){
            for(auto& r:b)if(r.n){
                auto& dest=r.proof?pp:tt;
                int& id=(r.proof?p:t).at(abs(r.n));
                if(!id){dest.push_back(abs(r.n));id=dest.size();}
                r.n=r.n<0?-id:id;
            }
        };
        update(common);update(powers);
        for(auto b:live)update(*b);
        dst.put(25);
        dst.put(pp.size());dst.put(tt.size());
        for(int i:pp)dst.put(i);
        for(int i:tt)dst.put(i);
        steps=pp.size();syntax=tt.size();
    }
    State join(int d,Bank& prior,Reg l,Reg cap){
        // The caller preserves prior, which may be an earlier midpoint.
        if(d==0){
            auto s=use(layers%2?"odd":"even",{l,cap},{&prior});
            ++layers;
            return s;
        }
        Bank args{l,cap,powers[d-1]};
        live.push_back(&args);
        auto first=join(d-1,prior,l,cap);
        args.push_back(first.proof);
        live.push_back(&first.ports);
        auto x=product(args[2],args[0]),y=product(args[2],args[1]);
        auto second=join(d-1,first.ports,x,y);
        auto combined=use("pair",args,{&prior,&first.ports,&second.ports},args[3],second.proof);
        second.proof=combined.proof;
        live.pop_back();live.pop_back();
        if(d==5){
            Bank keep{second.proof};
            live.push_back(&second.ports);
            live.push_back(&keep);
            collect();
            live.pop_back();live.pop_back();
            second.proof=keep[0];
        }
        return second;
    }
    void run(int depth){
        auto seed=use("seed");
        Bank initial{seed.proof};
        live.push_back(&seed.ports);
        live.push_back(&initial);
        auto final=join(depth,seed.ports,one,K);
        auto done=use("end",{{},{},powers.at(depth)},{&seed.ports,&final.ports},initial[0],final.proof);
        dst.put(26);dst.put(done.proof.n);
        dst.flush();
        if(fflush(stdout))throw runtime_error("flush failed");
        cerr<<"Emitted "<<layers<<" growth layers, "<<total<<" inferences, "<<terms<<" formula declarations\n";
    }
};
int main(int argc,char** argv){
    try{
        if(argc!=3)throw runtime_error("expected steps.txt and depth");
        size_t end;
        int d=stoi(argv[2],&end);
        if(argv[2][end] || d<0 || d>42)throw runtime_error("invalid depth");
        ifstream f(argv[1]);
        Writer w;
        w.load(f,d);
        w.run(d);
    }catch(const exception& e){
        cerr<<"Writer failed: "<<e.what()<<'\n';
        return 1;
    }
}

// Replay ordinary LK with two bounded definitions supplied by trace_check.py.
// Requires the driver to provide only freshly validated patterns.
// The requested conclusions are constructed here independently of the files.
// Equality of expressions and contexts always compares the complete data.
#include <algorithm>
#include <array>
#include <bitset>
#include <charconv>
#include <cstdint>
#include <deque>
#include <fstream>
#include <iostream>
#include <map>
#include <stdexcept>
#include <string>
#include <string_view>
#include <unordered_map>
#include <unordered_set>
#include <vector>
using namespace std;
using Id=int;
using List=vector<Id>;
using Bits=bitset<4096>;
using Payload=array<Id,10>;

void require(bool ok,const char* why){if(!ok)throw runtime_error(why);}

struct Key {char op; Id a,b;
    bool operator==(const Key& k)const{return op==k.op && a==k.a && b==k.b;}
};
struct Hash {
    size_t operator()(const Key& k)const noexcept{
        uint64_t z=(uint64_t(uint32_t(k.a))<<32) | uint32_t(k.b);
        z^=uint64_t(k.op)*0x9e3779b97f4a7c15ULL;
        z=(z^(z>>30))*0xbf58476d1ce4e5b9ULL;
        z=(z^(z>>27))*0x94d049bb133111ebULL;
        return z^(z>>31);
    }
};
struct Expr {
    char op;
    bool small;
    Id a,b;
    const Bits* vars;
};
struct Signature {
    unordered_set<Bits> supports;
    unordered_map<Key,Id,Hash> pool;
    map<pair<char,Payload>,Id> graphs;
    deque<Payload> fields;
    deque<Expr> objects{{'?',false,0,0,nullptr}};
    struct Sub {Id f=0,x=0,t=0,y=0;};
    vector<Sub> substitutions=vector<Sub>(1u<<19);
    Id zero,one;
    Signature(){zero=build('0');one=build('1');}
    const Expr& node(Id i)const{return objects.at(abs(i));}
    const Bits& fv(Id i)const{return *node(i).vars;}
    bool var(Id i)const{return i>0 && node(i).op=='v';}
    bool term(Id i)const{
        if(i<=0)return false;
        switch(node(i).op){case 'v':case '0':case '1':case '+':case '*':return true;}
        return false;
    }
    bool formula(Id i)const{return i!=0 && !term(abs(i));}
    bool literal(Id i)const{
        switch(node(i).op){case '<':case '=':case 'R':case 'S':case 'G':return true;}
        return false;
    }
    bool occurs(Id x,Id e)const{return fv(e).test(node(x).a);}
    Id add(char op,Id a,Id b,bool small,const Bits& vars){
        require(objects.size()<(1u<<30),"syntax limit");
        const auto* support=&*supports.insert(vars).first;
        objects.push_back({op,small,a,b,support});
        return int(objects.size()-1);
    }
    Id build(char op,Id a=0,Id b=0){
        Key key{op,a,b};
        auto old=pool.find(key);
        if(old!=pool.end())return old->second;
        Bits vars;
        bool small=true;
        switch(op){
            case '0':case '1':require(!a&&!b,"constant");break;
            case 'v':require(0<=a && a<4096 && !b,"name");vars.set(a);break;
            case '+':case '*':case '=':case '<':case 'R':
                require(term(a)&&term(b),"terms expected");
                vars=fv(a)|fv(b);
                break;
            case '|':
                require(formula(a)&&formula(b),"disjunction");
                vars=fv(a)|fv(b);
                small=node(a).small && node(b).small;
                break;
            case 'E':{
                require(var(a)&&formula(b),"quantifier");
                vars=fv(b);
                vars.reset(node(a).a);
                const Expr& g=node(b);
                small=b<0 && g.op=='|' && g.small && g.a<0 &&
                    node(g.a).op=='<' && node(g.a).a==a && !occurs(a,node(g.a).b);
                break;
            }
            default:throw runtime_error("unknown constructor");
        }
        Id i=add(op,a,b,small,vars);
        pool.emplace(key,i);
        return i;
    }
    Id graph(char op,const Payload& data){
        require(op=='S'||op=='G',"graph kind");
        auto key=make_pair(op,data);
        auto old=graphs.find(key);
        if(old!=graphs.end())return old->second;
        Id i=data[7],r=data[8],body=data[9];
        require(var(i)&&var(r)&&i!=r,"weight arguments");
        require(formula(body)&&node(body).small,"weight must be bounded");
        Bits vars=fv(body);
        vars.reset(node(i).a);
        vars.reset(node(r).a);
        for(int j=0;j<7;j++){
            require(term(data[j]),"graph argument");
            vars|=fv(data[j]);
        }
        Id k=add(op,int(fields.size()),0,true,vars);
        fields.push_back(data);
        graphs.emplace(key,k);
        return k;
    }
    Id sub(Id f,Id x,Id t){
        if(t==x||!occurs(x,f))return f;
        if(f==x)return t;
        if(f<0)return -sub(-f,x,t);
        size_t pos=(uint64_t(f)*104395303+uint64_t(x)*11939+t)%substitutions.size();
        Sub& slot=substitutions[pos];
        if(slot.f==f && slot.x==x && slot.t==t)return slot.y;
        auto [op,small,a,b,vars]=node(f);
        Id res;
        if(op=='E'){
            require(!occurs(a,t),"capture at quantifier");
            res=build(op,a,sub(b,x,t));
        }else if(op=='S'||op=='G'){
            Payload p=fields.at(a);
            if(x!=p[7]&&x!=p[8]&&occurs(x,p[9])){
                require(!occurs(p[7],t)&&!occurs(p[8],t),"capture at weight");
                p[9]=sub(p[9],x,t);
            }
            for(int j=0;j<7;j++)p[j]=sub(p[j],x,t);
            res=graph(op,p);
        }else{
            require(op!='v'&&op!='0'&&op!='1',"unexpected substitution");
            res=build(op,sub(a,x,t),sub(b,x,t));
        }
        slot={f,x,t,res};
        return res;
    }
    Id either(Id f,Id g){return build('|',f,g);}
    Id both(Id f,Id g){return -either(-f,-g);}
    Id implies(Id f,Id g){return either(-f,g);}
    Id all(Id x,Id f){return -build('E',x,-f);}
    Id sum(Id x,Id y){return build('+',x,y);}
    Id times(Id x,Id y){return build('*',x,y);}
    Id succ(Id x){return sum(x,one);}
    Id eq(Id x,Id y){return build('=',x,y);}
    Id lt(Id x,Id y){return build('<',x,y);}
    Id some(Id x,Id n,Id f){return build('E',x,both(lt(x,n),f));}
    Id every(Id x,Id n,Id f){return all(x,implies(lt(x,n),f));}
    Id name(int i){return build('v',i);}
    Id hyps(List premises,Id conclusion){
        for(auto p=premises.rbegin();p!=premises.rend();++p)conclusion=implies(*p,conclusion);
        return conclusion;
    }
    Id ands(List fs){
        Id f=fs.back();fs.pop_back();
        while(!fs.empty()){f=both(fs.back(),f);fs.pop_back();}
        return f;
    }
    // Build the exact sentences independently of the .goal files and proof writers.
    Id wphp(){
        Id n=name(141),x=name(142),z=name(143),y=name(144);
        Id twice=sum(n,n);
        Id xy=build('R',x,y),zy=build('R',z,y);
        Id total=every(x,twice,some(y,n,xy));
        Id collision=some(x,twice,some(z,twice,some(y,n,ands({xy,zy,-eq(x,z)}))));
        return all(n,implies(lt(zero,n),implies(total,collision)));
    }
    Id prime(Id p){
        Id d=name(3320),t=name(3319);
        Id divides=some(t,succ(p),eq(p,times(d,t)));
        Id noFactor=every(d,succ(p),implies(divides,either(eq(d,one),eq(d,p))));
        return both(lt(one,p),noFactor);
    }
    Id unbounded(){
        Id n=name(3017),p=name(3016);
        return all(n,build('E',p,both(lt(n,p),prime(p))));
    }
    Id bound(){
        Id a=name(3015),p=name(3016);
        Id upper=a,six=one;
        for(int i=1;i<11;i++)upper=times(upper,a);
        for(int i=1;i<6;i++)six=succ(six);
        return all(a,implies(-lt(a,six),some(p,succ(upper),both(lt(a,p),prime(p)))));
    }
    Id arithmetic(int num,Id x,Id y,Id z){
        require(term(x)&&term(y)&&term(z),"arithmetic arguments");
        switch(num){
            case 1:return eq(sum(x,zero),x);
            case 2:return eq(sum(sum(x,y),z),sum(x,sum(y,z)));
            case 3:return eq(sum(x,y),sum(y,x));
            case 4:
                require(var(z)&&!occurs(z,x)&&!occurs(z,y),"difference witness");
                return implies(lt(x,y),some(z,succ(y),eq(sum(x,z),y)));
            case 5:return either(eq(zero,x),lt(zero,x));
            case 6:return lt(zero,one);
            case 7:return implies(lt(zero,x),either(eq(one,x),lt(one,x)));
            case 8:return implies(lt(x,y),lt(sum(x,z),sum(y,z)));
            case 9:return eq(times(x,zero),zero);
            case 10:return eq(times(x,one),x);
            case 11:return eq(times(times(x,y),z),times(x,times(y,z)));
            case 12:return eq(times(x,y),times(y,x));
            case 13:return implies(both(lt(x,y),lt(zero,z)),lt(times(x,z),times(y,z)));
            case 14:return eq(times(x,sum(y,z)),sum(times(x,y),times(x,z)));
            case 15:return -lt(x,x);
            case 16:return implies(both(lt(x,y),lt(y,z)),lt(x,z));
            case 17:return either(lt(x,y),either(eq(x,y),lt(y,x)));
        }
        throw runtime_error("axiom number");
    }

};

struct Row {
    string_view op;
    List data;
    void parse(const string& s){
        size_t k=s.find_first_of(" \t\r");
        op=string_view(s).substr(0,k);
        require(!op.empty(),"empty instruction");
        data.clear();
        if(k==string::npos)return;
        auto p=s.data()+k, end=s.data()+s.size();
        while(p!=end){
            if(*p==' '||*p=='\t'||*p=='\r'){++p;continue;}
            int n=0;
            auto [q,err]=from_chars(p,end,n);
            require(err==errc() && n>-(1<<30) && n<(1<<30),"integer range");
            require(q==end || *q==' '||*q=='\t'||*q=='\r',"separator");
            data.push_back(n);
            p=q;
        }
    }
    void arity(size_t n)const{require(data.size()==n,"wrong argument count");}
};

struct Verifier:Signature {
    const bool relativized;
    explicit Verifier(bool allow_R):relativized(allow_R){}
    struct Instruction {char op;List args;};
    struct Pattern {vector<Instruction> code; Bits reserved;};
    map<char,Pattern> validated;
    void read_pattern(char kind,const string& path){
        ifstream input(path);
        require(input.is_open(),"missing validated pattern");
        auto& pattern=validated[kind];
        string line;
        bool done=false;
        while(getline(input,line)){
            require(!done,"trailing rule data");
            Row row;
            row.parse(line);
            if(row.op=="result"){
                row.arity(1);
                pattern.code.push_back({'!',row.data});
                done=true;
                continue;
            }
            require(row.op.size()==1,"pattern constructor");
            char c=row.op[0];
            if(c=='a'||c=='v')row.arity(1);
            else if(c=='D')row.arity(7);
            else if(c=='0'||c=='1')row.arity(0);
            else row.arity(2);
            if(c=='v')pattern.reserved.set(row.data[0]);
            pattern.code.push_back({c,row.data});
        }
        require(input.eof()&&!input.bad()&&done,"incomplete pattern");
    }
    // The repeated-block replay additionally checks the explicit
    // specializations and cuts against the closed program conclusions.
    virtual Id instantiate(char kind,const array<Id,9>& args){
        return fill(kind,validated.at(kind),args);
    }
    Id fill(char kind,const Pattern& pattern,const array<Id,9>& args){
        Id i=args[6],r=args[7],body=args[8];
        require(var(i)&&var(r)&&i!=r,"weight variables");
        require(formula(body)&&node(body).small,"unbounded input");
        for(int j=0;j<6;j++)require(term(args[j]),"numerical argument expected");
        for(Id a:args)require((fv(a)&pattern.reserved).none(),"capture by schema binder");
        List table{0};
        auto lookup=[&](Id n){
            require(n && size_t(abs(n))<table.size(),"pattern reference");
            Id e=table[abs(n)];
            require(n>0||formula(e),"negative pattern term");
            return n>0?e:-e;
        };
        for(auto& step:pattern.code){
            const auto& a=step.args;
            auto at=[&](size_t k){return lookup(a.at(k));};
            switch(step.op){
                case 'a':
                    require(a[0]>=0&&a[0]<6,"parameter index");
                    table.push_back(args[a[0]]);
                    break;
                case 'v':table.push_back(name(a[0]));break;
                case '0':table.push_back(zero);break;
                case '1':table.push_back(one);break;
                case 'R':
                    require(term(at(0))&&term(at(1))&&!occurs(r,at(0)),"simultaneous substitution");
                    table.push_back(sub(sub(body,i,at(0)),r,at(1)));
                    break;
                case 'D':
                    table.push_back(graph(kind,{at(0),at(1),at(2),at(3),at(4),at(5),at(6),i,r,body}));
                    break;
                case '!':require(formula(at(0)),"result");return at(0);
                default:table.push_back(build(step.op,at(0),at(1)));
            }
        }
        throw runtime_error("missing result");
    }
    List expr;
    vector<List> sequents;
    size_t lines=0,steps=0,ind=0,shorts=0,wides=0,keeps=0;
    Id lookup(int ref)const{
        require(ref!=0 && size_t(abs(ref))<expr.size(),"syntax reference");
        Id e=expr[abs(ref)];
        require(ref>0||formula(e),"negative term reference");
        return ref>0?e:-e;
    }
    Id F(int ref)const{
        Id e=lookup(ref);
        require(formula(e),"formula expected");
        return e;
    }
    const List& proof(int ref)const{
        require(ref>0 && size_t(ref)<sequents.size(),"proof reference");
        return sequents[ref];
    }
    static void remove_one(List& ctx,Id f){
        auto it=find(ctx.begin(),ctx.end(),f);
        require(it!=ctx.end(),"missing principal formula");
        ctx.erase(it);
    }
    List without(int p,Id f)const{
        List ctx=proof(p);
        remove_one(ctx,f);
        return ctx;
    }
    bool declare(const Row& row){
        if(row.op.size()!=1)return false;
        char c=row.op[0];
        auto& a=row.data;
        Id result;
        switch(c){
            case '0':case '1':row.arity(0);result=build(c);break;
            case 'v':row.arity(1);result=name(a[0]);break;
            case 'S':case 'G':{
                require(validated.count(c),"graph without definition");
                row.arity(10);
                Payload p;
                for(int j=0;j<10;j++)p[j]=lookup(a[j]);
                result=graph(c,p);
                break;
            }
            case 'R':
                require(relativized,"oracle letter in arithmetic proof");
                [[fallthrough]];
            case '+':case '*':case '=':case '<':case 'E':case '|':
                row.arity(2);result=build(c,lookup(a[0]),lookup(a[1]));break;
            default:return false;
        }
        expr.push_back(result);
        return true;
    }
    virtual void inference(const Row& row){
        const auto& a=row.data;
        auto op=row.op;
        auto X=[&](int j){return lookup(a.at(j));};
        List out;
        if(op=="keep"){
            vector<List> next(1);
            next.reserve(a.size()+1);
            for(int p:a)next.push_back(proof(p));
            sequents.swap(next);
            keeps++;
            return;
        }
        if(op=="id"){
            row.arity(1);
            Id f=F(a[0]);require(literal(f),"atomic identity");
            out={f,-f};
        }else if(op=="refl"){
            row.arity(1);out={eq(X(0),X(0))};
        }else if(op=="eq"){
            row.arity(4);
            Id x=X(0),s=X(1),t=X(2),f=F(a[3]);
            require(var(x)&&term(s)&&term(t)&&literal(f),"equality substitution");
            out={-eq(s,t),-sub(f,x,s),sub(f,x,t)};
        }else if(op=="pa"){
            row.arity(4);out={arithmetic(a[0],X(1),X(2),X(3))};
        }else if(op=="ind"){
            row.arity(2);
            Id x=X(0),f=F(a[1]);
            require(var(x)&&node(f).small,"induction must be bounded");
            Id init=sub(f,x,zero),step=all(x,implies(f,sub(f,x,succ(x))));
            out={hyps({init,step},all(x,f))};ind++;
        }else if(op=="sum"||op=="wide"){
            row.arity(9);
            out={instantiate(op=="sum"?'S':'G',{X(0),X(1),X(2),X(3),X(4),X(5),X(6),X(7),X(8)})};
            if(op=="sum")shorts++;else wides++;
        }else if(op=="w"||op=="c"){
            row.arity(2);Id f=F(a[1]);
            out=proof(a[0]);
            if(op=="w")out.push_back(f);
            else{
                require(count(out.begin(),out.end(),f)>=2,"contraction multiplicity");
                remove_one(out,f);
            }
        }else if(op=="cut"){
            row.arity(3);Id f=F(a[2]);
            out=without(a[0],f);
            List other=without(a[1],-f);
            out.insert(out.end(),other.begin(),other.end());
        }else if(op=="or"){
            row.arity(3);
            Id f=F(a[1]),g=F(a[2]);
            out=without(a[0],f);remove_one(out,g);out.push_back(either(f,g));
        }else if(op=="and"){
            row.arity(4);
            Id f=F(a[2]),g=F(a[3]);
            out=without(a[0],f);
            require(out==without(a[1],g),"conjunction context");
            out.push_back(both(f,g));
        }else if(op=="all"||op=="ex"){
            row.arity(4);
            Id x=X(1),f=F(a[2]),t=X(3);
            require(var(x)&&term(t),"quantifier arguments");
            out=without(a[0],sub(f,x,t));
            if(op=="ex")out.push_back(build('E',x,f));
            else{
                out.push_back(all(x,f));
                require(var(t),"eigenvariable expected");
                for(Id h:out)require(!occurs(t,h),"free eigenvariable");
            }
        }else throw runtime_error("unknown inference");
        sort(out.begin(),out.end());
        sequents.push_back(move(out));
        steps++;
    }
    Id read(const string& path,Id target=0){
        ifstream input(path);
        require(input.is_open(),"cannot open file");
        lines=steps=ind=shorts=wides=keeps=0;
        expr={0};
        sequents={{}};
        string line;
        Row row;
        bool done=false;
        try{
            while(getline(input,line)){
                lines++;
                require(!done,"trailing line");
                row.parse(line);
                if(declare(row))continue;
                if(!target){
                    require(row.op=="goal","target expected");
                    row.arity(1);
                    target=F(row.data[0]);
                    require(fv(target).none(),"open goal");
                    done=true;
                }else if(row.op=="end"){
                    row.arity(1);
                    require(proof(row.data[0])==List{target},"wrong conclusion");
                    done=true;
                }else inference(row);
            }
            require(input.eof()&&!input.bad()&&done,"incomplete file");
            return target;
        }catch(const exception& e){throw runtime_error(path+":"+to_string(lines)+" "+e.what());}
    }
};
#ifndef LK_VERIFIER_LIBRARY
int main(int argc,char** argv){
    try{
        // The original four-argument invocation always checks pure arithmetic.
        const bool wphp=argc==6 && string_view(argv[5])=="--wphp";
        require(argc==5 || wphp,"usage: verifier S.rule G.rule goal proof [--wphp]");
        Verifier checker(wphp);
        checker.read_pattern('S',argv[1]);
        checker.read_pattern('G',argv[2]);
        Id goal=checker.read(argv[3]);
        if(wphp){
            require(goal==checker.wphp(),"wrong statement of relativized WPHP");
            checker.read(argv[4],goal);
            cout<<"Verified relativized WPHP (2n to n) in I-Delta-0(R).\n";
        }else{
            require(goal==checker.unbounded(),"wrong statement of unboundedness");
            checker.read(argv[4],goal);
            require(checker.proof(616353)==List{checker.bound()},"missing a^11 bound");
            require(checker.proof(616350)==List{checker.both(checker.bound(),goal)},"joint theorem missing");
            cout<<"Verified both arithmetic sentences, including the a^11 bound. No R declarations.\n";
        }
        cout<<"OK  "<<checker.steps<<" inferences, "<<checker.ind<<" bounded inductions, "
            <<checker.expr.size()-1<<" declarations, "<<checker.shorts<<" S and "
            <<checker.wides<<" G instantiations, "<<checker.keeps<<" keep lists\n";
    }catch(const exception& e){cerr<<"REJECT  "<<e.what()<<'\n';return 1;}
}
#endif

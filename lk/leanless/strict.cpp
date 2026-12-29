// Strict fragment of prime_verify.cpp in idelta0-primes c0e96ef.
// Primitive one-sided LK. The target must be supplied as a separate closed formula.
// There are no definitions and no rule templates. R is the only oracle.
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
        switch(node(i).op){case '<':case '=':case 'R':return true;}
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
    List expr;
    vector<List> sequents;
    size_t lines=0,steps=0,ind=0,keeps=0;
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
            case 'R':
            case '+':case '*':case '=':case '<':case 'E':case '|':
                row.arity(2);result=build(c,lookup(a[0]),lookup(a[1]));break;
            default:return false;
        }
        expr.push_back(result);
        return true;
    }
    void inference(const Row& row){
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
        lines=steps=ind=keeps=0;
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

int main(int argc,char **argv){
    try{
        require(argc==3,"usage: strict goal proof");
        Verifier checker;
        Id target=checker.read(argv[1]);
        checker.read(argv[2],target);
        cout<<"OK  "<<checker.steps<<" inferences, "<<checker.ind
            <<" bounded inductions, "<<checker.expr.size()-1<<" declarations, "
            <<checker.keeps<<" keep lists"<<endl;
    } catch (const exception &e) {
        cerr<<"REJECT  "<<e.what()<<endl;
        return 1;
    }
}

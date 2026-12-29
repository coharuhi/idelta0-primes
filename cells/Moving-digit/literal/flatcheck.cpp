// Standalone tree checker for literal prefix syntax. C++17, little endian.
// No syntax declarations, proof references, external lemmas or interning.
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <string>
#include <stdexcept>
#include <set>
#include <vector>
#include <utility>
using namespace std;
using Token=char16_t;
using Expr=u16string;
struct Order {
    bool operator()(const Expr& a,const Expr& b)const {
        return a.size()!=b.size()?a.size()<b.size():
               memcmp(a.data(),b.data(),a.size()*2)<0;
    }
};
#ifdef STRICT_LK
using Seq=multiset<Expr,Order>;
#else
using Seq=set<Expr,Order>;
#endif
bool erase_one(Seq& s,const Expr& a) {
    auto i=s.find(a);
    if(i==s.end())return false;
    s.erase(i); return true;
}
uint64_t steps=0,inductions=0,printed=0,arguments=0;
void need(bool t,const char* msg="invalid inference"){ if(!t)throw msg; }
template<class T>T get(FILE* f=stdin) {
    T t; need(fread(&t,sizeof(T),1,f)==1,"truncated file"); return t;
}
Expr readword(FILE* f=stdin) {
    auto n=get<uint32_t>(f);
    need(n&&n<(1u<<26),"bad expression size");
    Expr a(n,0);
    need(fread(a.data(),2,n,f)==n,"truncated expression");
    return a;
}
bool variable(Token a){return a>=256&&a<256+8192;}
bool atom(Token a){return a=='='||a=='<'||a=='R';}
bool var(const Expr& a){return a.size()==1&&variable(a[0]);}

// Each pass below handles one expression. bound checks the restriction on
// existential nodes in induction matrices. closed is for the external goal.
struct Parse {
    const Expr& a; size_t p=0; bool bound=false,closed=false;
    vector<unsigned> scope;
    void expr(bool formula,int depth=0) {
        need(depth<16384,"expression too deep");
        Token c=a.at(p++);
        if(!formula){
            if(variable(c)){if(closed)need(scope[c-256]>0,"open goal");return;}
            if(c=='0'||c=='1')return;
            need(c=='+'||c=='*',"term syntax");
        }else if(c=='!'){
            need(a.at(p)!='!',"double negation");
            expr(true,depth+1);return;
        }else if(c=='E'){
            Token x=a.at(p++);need(variable(x),"bad binder");
            if(bound){
                need(a.compare(p,4,u"!|!<")==0 && a.at(p+4)==x,"unbounded quantifier");
                auto start=p; p+=5;
                expr(false,depth+1);
                for(auto i=start+5;i<p;i++)need(a[i]!=x,"variable in own bound");
                p=start;
            }
            if(closed)scope[x-256]++;
            expr(true,depth+1);
            if(closed)scope[x-256]--;
            return;
        }else need(atom(c)||c=='|',"formula syntax");
        expr(c=='|',depth+1);expr(c=='|',depth+1);
    }
    void check(bool formula){
        if(closed)scope.resize(8192);
        expr(formula);need(p==a.size(),"extra syntax");
    }
};
Expr arg(bool isformula=true,bool bounded=false){
    auto f=readword();arguments+=f.size();
    Parse{f,0,bounded}.check(isformula);return f;
}
Expr term(){return arg(false);}
Expr name(){auto t=term();need(var(t),"variable required");return t;}

// Input expressions have already passed parsing. A disabled substitution
// traverses a body in which the source variable has been rebound.
struct Sub {
    const Expr& in; Token x; const Expr& t;
    Expr out; size_t p=0; bool found=false;
    void walk(bool active=true,bool capture=false) {
        Token c=in.at(p++);
        if(active&&c==x){
            found=true;need(!capture,"variable capture");
            out+=t;return;
        }
        out+=c;
        if(variable(c)||c=='0'||c=='1')return;
        if(c=='E'){
            Token y=in.at(p++);out+=y;
            walk(active&&y!=x,capture||t.find(y)!=Expr::npos);return;
        }
        walk(active,capture);
        if(c!='!')walk(active,capture);
    }
};
Expr sub(const Expr& a,const Expr& x,const Expr& t){
    Sub s{a,x[0],t,{}};s.out.reserve(a.size());s.walk();return move(s.out);
}
bool occurs(const Expr& x,const Expr& f){
    if(f.find(x[0])==Expr::npos)return false;
    const Expr dummy=u"0";
    Sub s{f,x[0],dummy,{}};s.walk();return s.found;
}

Expr neg(const Expr& a){return a[0]=='!'?a.substr(1):u"!"+a;}
Expr add(const Expr& a,const Expr& b){return u"+"+a+b;}
Expr mul(const Expr& a,const Expr& b){return u"*"+a+b;}
Expr eq(const Expr& a,const Expr& b){return u"="+a+b;}
Expr lt(const Expr& a,const Expr& b){return u"<"+a+b;}
Expr join(const Expr& a,const Expr& b){return u"|"+a+b;}
Expr both(const Expr& a,const Expr& b){return neg(join(neg(a),neg(b)));}
Expr imp(const Expr& a,const Expr& b){return join(neg(a),b);}
Expr ex(const Expr& x,const Expr& a){return u"E"+x+a;}
Expr all(const Expr& x,const Expr& a){return neg(ex(x,neg(a)));}
const Expr Z=u"0",O=u"1";
Expr arithmetic(){
    auto i=get<uint16_t>(); auto a=term(),b=term(),c=term();
    switch(i){
    case 1:return eq(add(a,Z),a);
    case 2:return eq(add(add(a,b),c),add(a,add(b,c)));
    case 3:return eq(add(a,b),add(b,a));
    case 4:need(var(c)&&!occurs(c,a)&&!occurs(c,b),"gap variable");
           return imp(lt(a,b),ex(c,both(lt(c,add(b,O)),eq(add(a,c),b))));
    case 5:return join(eq(Z,a),lt(Z,a));
    case 6:return lt(Z,O);
    case 7:return imp(lt(Z,a),join(eq(O,a),lt(O,a)));
    case 8:return imp(lt(a,b),lt(add(a,c),add(b,c)));
    case 9:return eq(mul(a,Z),Z);
    case 10:return eq(mul(a,O),a);
    case 11:return eq(mul(mul(a,b),c),mul(a,mul(b,c)));
    case 12:return eq(mul(a,b),mul(b,a));
    case 13:return imp(both(lt(a,b),lt(Z,c)),lt(mul(a,c),mul(b,c)));
    case 14:return eq(mul(a,add(b,c)),add(mul(a,b),mul(a,c)));
    case 15:return neg(lt(a,a));
    case 16:return imp(both(lt(a,b),lt(b,c)),lt(a,c));
    case 17:return join(lt(a,b),join(eq(a,b),lt(b,a)));
    default:throw "unknown axiom";
    }
}

vector<Seq> stk;
Seq pop(){
    need(!stk.empty(),"missing premise");Seq s=move(stk.back());stk.pop_back();return s;
}
Seq infer(int op){
    if(op=='i'){
        auto a=arg();
#ifdef STRICT_LK
        need(atom(a.at(a[0]=='!')),"non-atomic identity");
#endif
        return {a,neg(a)};
    }
    if(op=='r'){auto t=term();return {eq(t,t)};}
    if(op=='p')return {arithmetic()};
    if(op=='q'){
        auto x=name(),s=term(),t=term(),a=arg();
        need(atom(a.at(a[0]=='!')),"non-atomic equality context");
        return {neg(eq(s,t)),neg(sub(a,x,s)),sub(a,x,t)};
    }
    if(op=='d'){
        auto x=name(),a=arg(true,true);inductions++;
        return {imp(sub(a,x,Z),imp(all(x,imp(a,sub(a,x,add(x,O)))),all(x,a)))};
    }
    if(op=='a'||op=='c'){
        auto right=pop(),left=pop();
        auto a=arg(),b=op=='c'?neg(a):arg();
        need(erase_one(left,a)&&erase_one(right,b),"binary principal missing");
#ifdef STRICT_LK
        if(op=='a')need(left==right,"unequal contexts");
        else left.merge(right);
#else
        left.merge(right);
#endif
        if(op=='a')left.insert(both(a,b));
        return left;
    }
    auto s=pop();
#ifdef STRICT_LK
    if(op=='w'){s.insert(arg());return s;}
    if(op=='k'){
        auto a=arg();
        need(erase_one(s,a)&&s.count(a)>0,"contraction requires two");
        return s;
    }
#endif
    if(op=='o'){
        auto a=arg(),b=arg();
#ifdef STRICT_LK
        need(erase_one(s,a)&&erase_one(s,b),"disjunction principal missing");
#else
        auto n=s.erase(a);n+=s.erase(b);
        need(n>0,"disjunction principal missing");
#endif
        s.insert(join(a,b));
    }else if(op=='e'||op=='u'){
        auto x=name(),a=arg(),t=op=='e'?term():name();
        need(erase_one(s,sub(a,x,t)),"quantifier principal missing");
        s.insert(op=='e'?ex(x,a):all(x,a));
        if(op=='u')for(auto& f:s)need(!occurs(t,f),"eigenvariable");
    }else throw "unknown rule";
    return s;
}
int main(int argc,char** argv){
    try{
        uint16_t one=1;need(*reinterpret_cast<unsigned char*>(&one)==1&&sizeof(Token)==2,
                            "requires little endian with 16-bit char16_t");
        need(argc==2,"usage: flatcheck GOAL < PROOF");
        FILE* file=fopen(argv[1],"rb");need(file,"no goal");
        auto goal=readword(file);
        need(fgetc(file)==EOF&&!ferror(file),"extra goal bytes");fclose(file);
        Parse{goal,0,false,true}.check(true);
        while(int op=get<uint16_t>()){
            steps++;
            auto result=infer(op);
            auto count=get<uint16_t>();
            need(count==result.size(),"sequent length");
            Seq actual;
            for(unsigned i=0;i<count;i++){
                auto f=readword();printed+=f.size();
                need(erase_one(result,f),"wrong printed formula");
                actual.insert(move(f));
            }
            stk.push_back(move(actual));
        }
        need(getchar()==EOF&&!ferror(stdin),"extra bytes");
        need(stk.size()==1&&stk[0].size()==1&&*stk[0].begin()==goal,"final sequent");
    #ifdef STRICT_LK
        printf("OK STRICT ");
#else
        printf("OK ");
#endif
        printf("LITERAL  %llu inferences, %llu inductions, %llu sequent tokens, %llu argument tokens\n",
               (unsigned long long)steps,(unsigned long long)inductions,
               (unsigned long long)printed,(unsigned long long)arguments);
        return 0;
    }catch(const exception& e){
        fprintf(stderr,"rejected at step %llu: %s\n",(unsigned long long)steps,e.what());return 1;
    }catch(const char* msg){
        fprintf(stderr,"rejected at step %llu: %s\n",(unsigned long long)steps,msg);return 1;
    }
}

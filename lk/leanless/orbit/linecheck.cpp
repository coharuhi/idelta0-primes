// Standalone one-sided LK checker. Compile with -std=c++17.
// Goal and proof have separate declaration numbers. keep copies sequents.
// All syntax remains available. There are no garbage collection hints.
#include <algorithm>
#include <charconv>
#include <cstdint>
#include <deque>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <array>
#include <vector>
using namespace std;

using U=uint32_t;
using List=vector<U>;
void check(bool b,const char* why){if(!b)throw runtime_error(why);}

// A variable set is a tree over 8192 bits. Four quaternary levels
// select one of 256 words. At height zero the reference is the word
// itself. Zero denotes the empty set at every height.
using Block=array<U,4>;
deque<Block> blocks(1);
U intern(const Block& b){
    if(b==Block{})return 0;
    auto hash=[](const Block& a){
        uint64_t k=0;
        for(U x:a)k=(k+x)*0x9e3779b97f4a7c15ULL;
        return U(k^(k>>31));
    };
    static vector<U> pos(1<<15);
    check(blocks.size()<(1u<<30),"set limit");
    if(blocks.size()*3>pos.size()*2){
        pos.assign(pos.size()*2,0);
        for(U p=1;p<blocks.size();p++){
            size_t i=hash(blocks[p])%pos.size();
            while(pos[i])i=(i+1)%pos.size();
            pos[i]=p;
        }
    }
    size_t i=hash(b)%pos.size();
    while(pos[i]){
        if(b==blocks[pos[i]])return pos[i];
        i=(i+1)%pos.size();
    }
    blocks.push_back(b);
    return pos[i]=blocks.size()-1;
}
U single(U x){
    U r=1u<<(x&31);
    for(int k=5;k<=11;k+=2){
        Block b{};
        b[(x>>k)&3]=r;
        r=intern(b);
    }
    return r;
}
bool contains(U r,U x){
    for(int k=11;k>=5;k-=2)r=blocks.at(r)[(x>>k)&3];
    return (r>>(x&31))&1;
}
U mergevars(U i,U j,bool erase=false,int h=4){
    if(i==0||j==0)return erase?i:i|j;
    if(i==j)return erase?0:i;
    if(!h)return erase?(i&~j):(i|j);
    struct Slot {U a=0,b=0,r=0; int kind=0;};
    static vector<Slot> memo(1<<20);
    int kind=2*h+erase;
    auto &s=memo[(i*100003u+j*77777u+kind*317u)%memo.size()];
    if(s.a==i&&s.b==j&&s.kind==kind)return s.r;
    Block b;
    for(int k=0;k<4;k++)b[k]=mergevars(blocks.at(i)[k],blocks.at(j)[k],erase,h-1);
    U r=intern(b);
    s={i,j,r,kind};
    return r;
}
// Internal references are even, except for odd negated formulas.
// The node with index zero is never accessible.
struct Node { U x,y,free,prev; char op; bool bounded; };
deque<Node> nodes(1);
vector<U> first(1<<25);
const Node& at(U a){return nodes.at(a/2);}
bool atom(U a){char c=at(a).op;return c=='='||c=='<'||c=='R';}
bool formula(U a){return atom(a)||at(a).op=='|'||at(a).op=='E';}
bool term(U a){return a>0 && !(a&1) && !formula(a);}
bool var(U a){return at(a).op=='v';}
bool occurs(U x,U e){
    check(var(x),"variable required");
    return contains(at(e).free,at(x).x);
}
U make(char op,U x=0,U y=0){
    uint64_t k=(uint64_t(x)<<32)+y;
    k=(k*1000003+op)*0x9e3779b97f4a7c15ULL;
    U &bucket=first[(k^(k>>27)^(k>>49))&(first.size()-1)];
    for(U p=bucket;p;p=at(p).prev){
        auto &a=at(p);
        if(a.x==x && a.y==y && a.op==op)return p;
    }
    bool small=true;
    U fv=0;
    if(op=='v'){
        check(x<8192 && !y,"name");fv=single(x);
    }else if(op=='0'||op=='1'){
        check(!x&&!y,"constant");
    }else if(op=='E'){
        check(var(x)&&formula(y),"quantifier");
        fv=mergevars(at(y).free,at(x).free,true);
        const auto &m=at(y);
        // Exists x. (x<t AND p) is encoded by E x -(OR -(x<t) -p).
        small=(y&1) && m.op=='|' && (m.x&1) && at(m.x).op=='<'
           && at(m.x).x==x && !occurs(x,at(m.x).y) && at(m.y).bounded;
    }else{
        if(op=='|'){
            check(formula(x)&&formula(y),"or operands");
            small=at(x).bounded && at(y).bounded;
        }else{
            check(op=='+'||op=='*'||op=='='||op=='<'||op=='R',"constructor");
            check(term(x)&&term(y),"term arguments");
        }
        fv=mergevars(at(x).free,at(y).free);
    }
    check(nodes.size()<(1u<<30),"node limit");
    nodes.push_back({x,y,fv,bucket,op,small});
    bucket=2*(nodes.size()-1);
    if(nodes.size()%(1<<22)==0)cerr<<nodes.size()<<" expressions, "<<blocks.size()<<" variable blocks\n";
    return bucket;
}

U sub(U e,U x,U t){
    if(e==x)return t;
    if(x==t || !occurs(x,e))return e;
    if(e&1)return sub(e^1,x,t)^1;
    struct Slot {U e=0,x=0,t=0,out=0;};
    static vector<Slot> memo(1<<20);
    Slot &s=memo[(e*123456791u+x*65537u+t*131071u)%memo.size()];
    if(s.e==e && s.x==x && s.t==t)return s.out;
    Node a=at(e);
    check(a.op!='v' && a.op!='0' && a.op!='1',"bad substitution");
    if(a.op=='E')check(!occurs(a.x,t),"capture at quantifier");
    U left=a.op=='E'?a.x:sub(a.x,x,t);
    U result=make(a.op,left,sub(a.y,x,t));
    s={e,x,t,result};
    return result;
}

U yes(U x,U y){return make('|',x,y);}
U imply(U x,U y){return yes(x^1,y);}
U both(U x,U y){return yes(x^1,y^1)^1;}
U all(U x,U p){return make('E',x,p^1)^1;}
U eq(U x,U y){return make('=',x,y);}
U lt(U x,U y){return make('<',x,y);}
U add(U x,U y){return make('+',x,y);}
U mul(U x,U y){return make('*',x,y);}
U zero,one;
U plus1(U x){return add(x,one);}

U arithmetic(int k,U a,U b,U c){
    check(term(a)&&term(b)&&term(c),"arithmetic terms");
    switch(k){
        case 1:return eq(add(a,zero),a);
        case 2:return eq(add(add(a,b),c),add(a,add(b,c)));
        case 3:return eq(add(a,b),add(b,a));
        case 4:
            check(var(c)&&!occurs(c,a)&&!occurs(c,b),"fresh difference variable");
            return imply(lt(a,b),make('E',c,both(lt(c,plus1(b)),eq(add(a,c),b))));
        case 5:return yes(eq(zero,a),lt(zero,a));
        case 6:return lt(zero,one);
        case 7:return imply(lt(zero,a),yes(eq(one,a),lt(one,a)));
        case 8:return imply(lt(a,b),lt(add(a,c),add(b,c)));
        case 9:return eq(mul(a,zero),zero);
        case 10:return eq(mul(a,one),a);
        case 11:return eq(mul(mul(a,b),c),mul(a,mul(b,c)));
        case 12:return eq(mul(a,b),mul(b,a));
        case 13:return imply(both(lt(a,b),lt(zero,c)),lt(mul(a,c),mul(b,c)));
        case 14:return eq(mul(a,add(b,c)),add(mul(a,b),mul(a,c)));
        case 15:return lt(a,a)^1;
        case 16:return imply(both(lt(a,b),lt(b,c)),lt(a,c));
        case 17:return yes(lt(a,b),yes(eq(a,b),lt(b,a)));
        default:throw runtime_error("axiom number");
    }
}


// The proof may discard lines by selecting an ordered list of live sequents.
struct File {
    deque<U> syntax{0};
    deque<List> proof;
    uint64_t lines=0,steps=0,ind=0,keeps=0,bytes=0;
    List copy(int n)const{
        check(n>0&&size_t(n)<=proof.size(),"proof reference");
        return proof[n-1];
    }
    U expression(int n)const{
        check(n && size_t(abs(n))<syntax.size(),"syntax reference");
        U e=syntax[abs(n)];
        if(n>0)return e;
        check(formula(e),"negative term reference");
        return e^1;
    }
    static void take(List& s,U e){
        check(formula(e),"expected formula");
        auto p=find(s.begin(),s.end(),e);
        check(p!=s.end(),"missing principal formula");
        s.erase(p);
    }
    U read(const char* path,U goal=0){
        ifstream input(path);
        check(input.good(),"file error");
        string row;
        vector<int> v;
        U result=0;
        while(getline(input,row)){
            ++lines;
            bytes+=row.size()+1;
            check(!result,"trailing line");
            auto end=row.data()+row.size();
            const char *p=row.data();
            while(p!=end && *p!=' ')++p;
            string op(row.data(),p-row.data());
            v.clear();
            while(p!=end){
                check(*p++==' ',"missing space");
                int a;
                auto [q,err]=from_chars(p,end,a);
                check(err==errc{} && a>-(1<<30) && a<(1<<30),"integer range");
                p=q;v.push_back(a);
            }
            auto size=[&](size_t k){check(v.size()==k,"wrong arity");};
            auto get=[&](int i){return expression(v.at(i));};
            auto prop=[&](int i){U f=get(i);check(formula(f),"formula required");return f;};
            if(op=="0"||op=="1"){size(0);syntax.push_back(make(op[0]));continue;}
            if(op=="v"){size(1);syntax.push_back(make('v',v[0]));continue;}
            if(op.size()==1 && string("+*<=R|E").find(op[0])!=string::npos){
                size(2);syntax.push_back(make(op[0],get(0),get(1)));continue;
            }
            if(!goal){
                check(op=="goal","goal required");size(1);result=prop(0);
                check(at(result).free==0,"open goal");
                continue;
            }
            if(op=="end"){
                size(1);check(copy(v[0])==List{goal},"wrong conclusion");
                result=goal;
                continue;
            }
            if(op=="keep"){
                deque<List> next;
                for(int n:v)next.push_back(copy(n));
                next.swap(proof);++keeps;continue;
            }
            List out;
            if(op=="id"){
                size(1);U f=prop(0);check(atom(f),"atomic identity");out={f,f^1};
            }else if(op=="refl"){
                size(1);out={eq(get(0),get(0))};
            }else if(op=="eq"){
                size(4);U x=get(0),a=get(1),b=get(2),f=prop(3);
                check(var(x)&&term(a)&&term(b)&&atom(f),"equality substitution");
                out={eq(a,b)^1,sub(f,x,a)^1,sub(f,x,b)};
            }else if(op=="pa"){
                size(4);out={arithmetic(v[0],get(1),get(2),get(3))};
            }else if(op=="ind"){
                size(2);U x=get(0),f=prop(1);
                check(var(x)&&at(f).bounded,"induction must be bounded");
                U init=sub(f,x,zero),step=all(x,imply(f,sub(f,x,plus1(x))));
                out={imply(init,imply(step,all(x,f)))};
                ++ind;
            }else if(op=="w"||op=="c"){
                size(2);out=copy(v[0]);U f=prop(1);
                if(op=="w")out.push_back(f);
                else{
                    check(count(out.begin(),out.end(),f)>1,"contraction multiplicity");
                    take(out,f);
                }
            }else if(op=="or"){
                size(3);out=copy(v[0]);U a=prop(1),b=prop(2);
                take(out,a);take(out,b);out.push_back(yes(a,b));
            }else if(op=="and"||op=="cut"){
                size(op=="cut"?3:4);
                U a=prop(2),b=op=="cut"?(a^1):prop(3);
                out=copy(v[0]);List second=copy(v[1]);
                take(out,a);take(second,b);
                if(op=="and"){
                    check(out==second,"conjunction context");out.push_back(both(a,b));
                }else out.insert(out.end(),second.begin(),second.end());
            }else if(op=="all"||op=="ex"){
                size(4);out=copy(v[0]);U x=get(1),f=prop(2),t=get(3);
                check(var(x)&&term(t),"quantifier terms");take(out,sub(f,x,t));
                if(op=="ex")out.push_back(make('E',x,f));
                else{
                    check(var(t),"eigenvariable");
                    out.push_back(all(x,f));
                    for(auto e:out)check(!occurs(t,e),"free eigenvariable");
                }
            }else throw runtime_error("unknown inference");
            sort(out.begin(),out.end());
            proof.push_back(move(out));
            ++steps;
            if(steps%25000000==0)cerr<<steps<<" inferences\n";
        }
        check(input.eof()&&!input.bad()&&result,"incomplete file");
        return result;
    }
};
int main(int argc,char** argv){
    File goal,proof;
    try{
        check(argc==3,"usage: linecheck statement proof");
        zero=make('0');one=make('1');
        U expected=goal.read(argv[1]);
        proof.read(argv[2],expected);
        cout<<"OK  "<<proof.steps<<" inferences, "<<proof.ind<<" bounded inductions, "
            <<proof.syntax.size()-1<<" declarations, "<<proof.keeps<<" keep lists, "
            <<proof.bytes<<" text bytes, "<<nodes.size()-1<<" interned objects, "
            <<blocks.size()<<" variable blocks"<<endl;
    }catch(const exception& e){
        cerr<<"REJECT  "<<(proof.lines?"proof":"goal")<<" line "
            <<(proof.lines?proof.lines:goal.lines)<<" "<<e.what()<<endl;
        return 1;
    }
}

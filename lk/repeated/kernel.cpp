// Stream verifier for the primitive one-sided calculus of check.py.
// Exact structural interning. No definitions, extra leaves, or proof imports.
#include <chrono>
#include <climits>
#include <cstdio>
#include <sys/resource.h>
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
    unordered_map<Key,Id,Hash> pool,retained;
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
        if(op=='v'||(size_t(abs(a))<frontier && size_t(abs(b))<frontier)){
            auto prior=retained.find(key);
            if(prior!=retained.end())return prior->second;
        }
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
    // Avoid a recursion limit on a path through millions of binders.
    struct Visit {Id src,first;};
    vector<Visit> stack;
    // Preserve selected substitutions across collection. Otherwise a single
    // miss could cause a walk through the entire stack of previous graphs.
    map<array<int,3>,Id> old;
    vector<Sub> recent;
    size_t visited=0,frontier=1;
    bool checkpoint(Id i)const{
        auto& e=node(i);
        return e.op=='E' && (node(e.a).a==3100 || node(e.a).a==3106);
    }
    Id sub(Id f,Id x,Id t){
        if(t==x || !occurs(x,f))return f;
        auto slot=[&](Id i)->Sub&{
            return substitutions[(uint64_t(i)*104395303+uint64_t(x)*11939+t)%substitutions.size()];
        };
        Id next=f,value=0;
        while(true){
            ++visited;
            auto& prev=slot(abs(next));
            if(next==x)value=t;
            else if(!occurs(x,next))value=next;
            else if(prev.f==abs(next)&&prev.x==x&&prev.t==t)value=next<0?-prev.y:prev.y;
            else{
                auto p=node(next);
                if(abs(next)<int(frontier) && checkpoint(next)){
                    auto it=old.find({abs(next),x,t});
                    if(it!=old.end()){
                        prev={abs(next),x,t,it->second};
                        continue;
                    }
                }
                if(p.op=='E'){
                    require(!occurs(p.a,t),"variable capture");
                    stack.push_back({next,p.a});
                    next=p.b;
                }else{
                    require(p.op!='v'&&p.op!='0'&&p.op!='1',"unexpected substitution");
                    stack.push_back({next,0});
                    next=p.a;
                }
                continue;
            }
            while(true){
                if(stack.empty())return value;
                auto& item=stack.back();
                Id i=item.src;
                auto p=node(i);
                if(!item.first){
                    item.first=value;
                    next=p.b;
                    break;
                }
                Id y=build(p.op,item.first,value);
                slot(abs(i))={abs(i),x,t,y};
                if(checkpoint(i))recent.push_back({abs(i),x,t,y});
                value=i<0?-y:y;
                stack.pop_back();
            }
        }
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
    vector<int> expr{0};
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
                require(weights.empty(),"oracle in arithmetic");
                [[fallthrough]];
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
    // Build the primitive sentence directly from a block length and the
    // equations for reading digits. This code never reads a proof template.
    string weights;
    Id goal(int d){
        List parameters;
        Id function=0,ii=0,rr=0;
        Id actualN=0,actualK=0;
        if(!weights.empty()){
            ifstream input(weights);
            require(bool(input),"weight input");
            expr={0};
            string line;
            Row row;
            while(getline(input,line)){
                row.parse(line);
                if(row.op=="goal"){
                    row.arity(1);
                    function=F(row.data[0]);
                    require(node(function).small,"unbounded weight");
                    break;
                }
                require(declare(row),"invalid weight expression");
            }
            require(function && getline(input,line),"missing weight parameters");
            row.parse(line);
            require((row.op=="parameters" || row.op=="instance") && row.data.size()>=2,
                    "missing weight arguments");
            if(row.op=="instance"){
                // The input packages the weight with the pair of numerical
                // arguments as W and (N=K). This equation is never asserted.
                auto root=node(function);
                require(function<0 && root.op=='|' && root.b<0 && node(root.b).op=='=',
                        "expected weight and numerical arguments");
                auto limits=node(root.b);
                actualN=limits.a;actualK=limits.b;
                function=-root.a;
            }
            Bits mask=fv(function);
            ii=name(row.data[0]);rr=name(row.data[1]);
            require(ii!=rr,"identical argument names");
            mask.reset(node(ii).a);mask.reset(node(rr).a);
            if(actualN)mask|=fv(actualN)|fv(actualK);
            for(size_t j=2;j<row.data.size();++j){
                Id v=name(row.data[j]);
                require(mask.test(node(v).a),"extra weight parameter");
                mask.reset(node(v).a);parameters.push_back(v);
            }
            require(mask.none()&&!getline(input,line)&&input.eof(),"open or malformed weight");
        }
        Id h=name(480),B=name(500),U=name(481),b=name(482),N=name(537),K=name(534);
        if(actualN){N=actualN;K=actualK;}
        Id a=name(240),c=name(241),k=name(242),z=name(282),w=name(280),j=name(281);
        auto dy=[&](Id s){
            Id even=some(k,succ(a),eq(sum(k,k),a));
            return both(lt(zero,s),every(a,succ(s),every(c,succ(s),
                   implies(eq(times(a,c),s),implies(lt(one,a),even)))));
        };
        auto rank=[&](Id index,Id u){
            Id rem=some(j,succ(u),eq(w,sum(times(b,j),index)));
            return both(dy(u),some(w,succ(u),both(eq(sum(u,w),sum(one,times(B,w))),rem)));
        };
        auto read=[&](Id code,Id index,Id value){
            Id r=name(45),s=name(283),q=name(44);
            Id digit=sum(times(B,q),value);
            Id place=both(rank(index,r),every(s,r,-rank(index,s)));
            Id range=both(-lt(code,times(r,digit)),lt(code,times(r,succ(digit))));
            return some(r,succ(U),both(place,some(q,succ(code),range)));
        };
        auto weight=[&](Id x,Id v){
            return function?sub(sub(function,ii,x),rr,v):build('R',x,v);
        };
        List scale{h};
        for(int i=0;i<d;++i)scale.push_back(times(scale.back(),scale.back()));
        Id H=scale.back();
        Id e=name(3820),A=name(3105),V=name(3104);
        Id inner=both(implies(lt(A,e),weight(A,V)),either(lt(A,e),eq(V,zero)));
        Id ok=lt(h,succ(h)),outer=0;
        long long tick=0;
        // The cutoff e and the lower-level formula are identical across
        // all calls. Only the outermost layer needs the requested value.
        auto layer=[&](Id L,Id out,bool last){
            int base=3100+6*(tick%2),next=3100+6*(1-tick%2);
            Id p=name(base),i=name(base+1),x=name(base+2),y=name(base+3);
            Id u=name(base+4),start=name(base+5);
            Id s=last?zero:name(next+5),val=last?out:name(next+4);
            Id offset=sum(s,times(i,L));
            Id child=some(start,succ(offset),both(eq(start,offset),inner));
            Id inc=every(u,B,implies(child,eq(y,sum(x,u))));
            Id row=ands({read(p,i,x),read(p,succ(i),y),inc});
            Id rows=every(i,h,some(x,B,some(y,B,row)));
            Id tape=some(p,times(B,U),ands({read(p,zero,zero),rows,read(p,h,val)}));
            return both(implies(ok,tape),either(ok,eq(val,zero)));
        };
        auto unfold=[&](auto& self,int n,Id L)->void{
            if(n>0){
                self(self,n-1,L);self(self,n-1,times(scale[n-1],L));
            }else if(tick+1==(1LL<<d))outer=L;
            else{inner=layer(L,zero,false);++tick;}
        };
        unfold(unfold,d,one);
        auto graph=[&](Id s,Id v){
            Id inside=lt(e,succ(N));
            Id body=both(implies(inside,layer(outer,v,true)),either(inside,eq(v,zero)));
            return some(e,succ(s),both(eq(e,s),body));
        };
        Id t=name(1550),v=name(1560),x=name(1570),y=name(1571);
        auto conditions=[&](auto g,Id bound){
            return List{all(t,some(v,B,g(t,v))),
                all(t,every(x,B,implies(g(t,x),-lt(bound,x)))),
                all(t,every(x,B,every(y,B,hyps({g(t,x),g(t,y)},eq(x,y)))))};
        };
        auto inputs=conditions(weight,K),conclusions=conditions(graph,times(N,K));
        Id p=name(2600),q=name(2601),l=name(2602),s=name(531);
        Id init=every(p,B,implies(graph(zero,p),eq(p,zero)));
        Id next=every(s,N,every(p,B,implies(graph(succ(s),p),every(q,B,
                implies(graph(s,q),every(l,B,implies(weight(s,l),eq(p,sum(q,l)))))))));
        Id result=hyps({lt(h,b),eq(B,succ(b)),dy(B),some(z,succ(U),rank(h,z)),lt(one,B),
                         inputs[0],inputs[1],inputs[2],lt(zero,h),lt(times(H,K),B),-lt(H,N)},
                        ands({conclusions[0],conclusions[1],conclusions[2],init,next}));
        if(!actualN)result=all(N,all(K,result));
        for(Id var:{b,U,B,h})result=all(var,result);
        for(auto it=parameters.rbegin();it!=parameters.rend();++it)result=all(*it,result);
        require(fv(result).none(),"open goal");
        return result;
    }

    // Keep references only to syntax and proofs still in scope. All
    // references are backward. Objects before the frontier retain their
    // existing numbers. No new object can be a child of an older object.
    void collect(){
        const Id start=frontier, last=objects.size();
        vector<int> remap(last-start);
        auto mark=[&](int i){if(abs(i)>=start)remap.at(abs(i)-start)=1;};
        for(auto i:expr)mark(i);
        for(auto& seq:sequents)for(int i:seq)mark(i);
        mark(zero);mark(one);
        for(Id j=last-1;j>=start;--j)if(remap[j-start]){
            auto p=objects[j];
            if(p.op!='v'){mark(p.a);mark(p.b);}
        }
        Id dest=start;
        for(int& i:remap)if(i)i=dest++;
        auto new_id=[&](int i)->int{
            if(abs(i)<start)return i;
            int k=remap.at(abs(i)-start);
            return i<0?-k:k;
        };
        pool.clear();
        for(Id j=start;j<last;++j)if(int id=new_id(j)){
            auto p=objects[j];
            if(p.op!='v'){p.a=new_id(p.a);p.b=new_id(p.b);}
            objects[id]=p;
            require(retained.emplace(Key{p.op,p.a,p.b},id).second,"renumbering");
        }
        objects.resize(dest);
        frontier=objects.size();
        for(auto& i:expr)i=new_id(i);
        for(auto& seq:sequents){
            for(auto& i:seq)i=new_id(i);
            sort(seq.begin(),seq.end());
        }
        zero=new_id(zero);one=new_id(one);
        for(auto s:recent){
            s={new_id(s.f),new_id(s.x),new_id(s.t),new_id(s.y)};
            if(s.f&&s.x&&s.t&&s.y)old[{s.f,s.x,s.t}]=s.y;
        }
        recent.clear();
        for(auto& s:substitutions){
            if(!s.f)continue;
            s={new_id(s.f),new_id(s.x),new_id(s.t),new_id(s.y)};
            if(!s.f||!s.x||!s.t||!s.y)s={};
        }
    }
    void verify(int depth){
        static const string_view tags[]={"0","1","v","+","*","<","=","R","|","E",
            "id","eq","pa","ind","refl","or","w","c","ex","all","and","cut"};
        static const int arities[]={0,0,1,2,2,2,2,2,2,2,1,4,4,2,1,3,2,2,4,4,4,3};
        static_assert(sizeof(int)==4);
        auto word=[](){
            int i;
            require(fread(&i,sizeof i,1,stdin)==1,"truncated file");
            require(i!=INT_MIN,"integer range");
            return i;
        };
        sequents={{}};
        Row row;
        auto begin=chrono::steady_clock::now();
        auto stats=[&](){
            struct rusage ru{};
            getrusage(RUSAGE_SELF,&ru);
            cerr<<"visits "<<visited<<" remembered "<<old.size()<<" checked "<<steps<<" inferences, "<<ind<<" inductions, "
                <<objects.size()<<" terms and formulas in memory, peak "<<ru.ru_maxrss/1024<<" MiB, "
                <<chrono::duration<double>(chrono::steady_clock::now()-begin).count()<<"s\n";
        };
        for(;;){
            ++lines;
            int op=word();
            if(op==26){
                Id top=word();
                require(getc(stdin)==EOF && !ferror(stdin),"trailing data");
                require(proof(top)==List{goal(depth)},"wrong final sequent");
                stats();
                cout<<"OK  depth "<<depth<<", "<<steps<<" primitive inferences, "<<ind<<" bounded inductions\n";
                return;
            }
            if(op==25){
                int n=word(),m=word();
                require(n>=0 && m>=0 && size_t(n)<sequents.size() && size_t(m)<expr.size(),"keep size");
                vector<List> kept(1);
                vector<int> ids(1);
                for(int j=0;j<n;++j)kept.push_back(proof(word()));
                for(int j=0;j<m;++j){
                    int i=word();
                    require(i>0,"invalid syntax retention");
                    ids.push_back(lookup(i));
                }
                kept.swap(sequents);ids.swap(expr);
                collect();
                ++keeps;
                if(keeps%32==0 || keeps==1)stats();
                continue;
            }
            require(op>=0 && op<int(size(tags)),"unknown instruction");
            row.op=tags[op];
            row.data.resize(arities[op]);
            for(auto& i:row.data)i=word();
            if(!declare(row))inference(row);
        }
    }
};

int main(int argc,char** argv){
    Verifier v;
    try{
        if(argc!=2&&argc!=3)throw runtime_error("depth [weight]");
        if(argc==3)v.weights=argv[2];
        size_t end;
        int d=stoi(argv[1],&end);
        require(!argv[1][end] && d>=0 && d<=42,"depth");
        v.verify(d);
    }catch(const exception& e){
        cerr<<"REJECT record "<<v.lines<<" after "<<v.steps<<" steps: "<<e.what()<<'\n';
        return 1;
    }
}

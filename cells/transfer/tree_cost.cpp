// Append to the checked set reader before its main function. This is
// accounting code. The projected strict derivation is never emitted.
#include <sstream>
using Count=uint64_t;
struct Totals {
    Count steps=0,seq=0,args=0;
    void add(const Totals &b) {steps+=b.steps;seq+=b.seq;args+=b.args;}
    void print(string mode)const{
        cout<<mode<<" "<<steps<<" steps "<<seq<<" sequent symbols "<<args<<" argument symbols\n";
    }
};
vector<Count> sizes;
vector<Totals> identities;
Count len(U x){return sizes.at(x/2)+(x&1);}
Count sum(const List &xs){Count s=0;for(U x:xs)s+=len(x);return s;}
void initialize(){
    // Same recursive atomic identities as Two-ranks/literal/strict.py.
    sizes.resize(nodes.size());identities.resize(nodes.size());
    for(U i=1;i<nodes.size();i++){
        auto [x,y,free,prev,op,bounded]=nodes[i];
        sizes[i]=(op=='v'||op=='0'||op=='1')?1:1+len(x)+len(y);
        U f=2*i;
        if(!formula(f))continue;
        auto& r=identities[i];
        auto step=[&](List a,List s){r.add({1,sum(s),sum(a)});};
        if(op=='|'){
            r.add(identities.at(x/2));r.add(identities.at(y/2));
            step({y},{x,x^1,y});
#ifdef PAIR_FIRST
            step({x},{y,y^1,x});
            step({x^1,y^1},{x,y,f^1});
            step({x,y},{f,f^1});
#else
            step({x,y},{f,x^1});
            step({x},{y,y^1,x});step({x,y},{f,y^1});
            step({x^1,y^1},{f,f^1});
#endif
        }else if(op=='E'){
            r.add(identities.at(y/2));
            step({x,y,x},{f,y^1});step({x,y^1,x},{f,f^1});
        }else step({f},{f,f^1});
    }
}
int orderKey(U f){return (f&1)?-int(f/2):int(f/2);}
void countTree(File &p,const char* path){
    check(!p.keeps,"no keep lists allowed");
    vector<bool> seen(p.steps+1,false);
    auto previous=[&](int i){
        check(i>0&&i<=int(p.steps)&&!seen.at(i),"reused premise");
        seen.at(i)=true;
        return p.copy(i);
    };
    initialize();
    Totals tree,cost;
    auto weaken=[&](List &s,const List &extra){
        List a=extra;
        sort(a.begin(),a.end(),[](U x,U y){
            return len(x)==len(y)?orderKey(x)<orderKey(y):len(x)<len(y);
        });
        for(U x:a){s.push_back(x);cost.add({1,sum(s),len(x)});}
    };
    auto uniqueList=[](List s){
        sort(s.begin(),s.end());
        s.erase(unique(s.begin(),s.end()),s.end());
        return s;
    };
    auto contract=[&](List s,Count a,const List &goal){
        cost.add({1,sum(s),a});
        auto keys=uniqueList(s);
        check(keys==goal,"projected sequent mismatch");
        sort(keys.begin(),keys.end(),[](U x,U y){return orderKey(x)<orderKey(y);});
        for(U x:keys)while(count(s.begin(),s.end(),x)>1){
            File::take(s,x);cost.add({1,sum(s),len(x)});
        }
    };
    ifstream in(path);
    string row,op;
    while(getline(in,row)){
        if(row.size()<2||row[1]==' ')continue; // declarations have a one-character operator
        istringstream input(row);
        input>>op;
        if(op=="end"){int i;input>>i;previous(i);break;}
        List l,r,args;
        int n=0,v;
        if(op=="cut"||op=="and")n=2;
        if(op=="ex"||op=="all"||op=="or")n=1;
        if(n){input>>v;l=previous(v);}
        if(n==2){input>>v;r=previous(v);}
        if(op=="pa")input>>v;
        while(input>>v)args.push_back(p.expression(v));
        auto &goal=p.proof.at(tree.steps);
        auto a=sum(args);
        tree.add({1,sum(goal),a});
        U x=args.at(0);
        if(op=="id"){cost.add(identities.at(x/2));continue;}
        if(op=="eq"){
            U b=args[1],c=args[2],f=args[3];
            contract({eq(b,c)^1,sub(f,x,b)^1,sub(f,x,c)},a,goal);
        }else if(!n)cost.add({1,sum(goal),a});
        else if(op=="cut"){
            File::take(l,x);File::take(r,x^1);l.insert(l.end(),r.begin(),r.end());
            contract(l,a,goal);
        }else if(op=="and"){
            U y=args[1];
            auto u=l,w=r;
            File::take(u,x);File::take(w,y);
            List e,g;
            for(U f:w)if(!binary_search(u.begin(),u.end(),f))e.push_back(f);
            for(U f:u)if(!binary_search(w.begin(),w.end(),f))g.push_back(f);
            weaken(l,e);weaken(r,g);
            u.insert(u.end(),e.begin(),e.end());u.push_back(both(x,y));
            contract(u,a,goal);
        }else if(op=="or"){
            U y=args[1];
            if(find(l.begin(),l.end(),x)==l.end())weaken(l,{x});
            File::take(l,x);
            if(find(l.begin(),l.end(),y)==l.end()){
                auto tmp=l;tmp.push_back(x);weaken(tmp,{y});l.push_back(y);
            }
            File::take(l,y);l.push_back(yes(x,y));
            contract(l,a,goal);
        }else{
            U y=args[1],t=args[2];
            File::take(l,sub(y,x,t));
            l.push_back(op=="ex"?make('E',x,y):all(x,y));
            contract(l,a,goal);
        }
    }
    check(tree.steps==p.steps&&find(seen.begin()+1,seen.end(),false)==seen.end(),"unused premise");
    tree.print("SET-TREE");
    cout<<p.ind<<" bounded inductions, each nonfinal inference used once\n";
    cost.print("STRICT-PROJECTION");
}
int main(int argc,char **argv){
    try{
        check(argc==3,"usage: tree_cost goal proof");
        zero=make('0');one=make('1');
        File goal,proof;
        proof.read(argv[2],goal.read(argv[1]));
        countTree(proof,argv[2]);
    }catch(const exception& e){cerr<<"REJECT "<<e.what()<<endl;return 1;}
}

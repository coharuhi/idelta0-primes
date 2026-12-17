// Check the interface between a proved register program and the main proof.
// The input to this executable must come from repeated.verify in this run.
// A proposed open formula only reaches the body after checking a cut on
// the actual general conclusion. Bare patterns are not proof certificates.
#define LK_VERIFIER_LIBRARY
#include "../prime_verify.cpp"

using Count = __uint128_t;

string digits(Count n){
    return (n>9?digits(n/10):string{}) + char('0'+n%10);
}

Count plus_count(Count x,Count y){
    require(x+y>=x,"inference count overflow");
    return x+y;
}

Count times_count(Count x,Count y){
    require(!x || (x*y)/x==y,"inference count overflow");
    return x*y;
}

struct Link : Verifier {
    explicit Link(bool allow_R) : Verifier(allow_R) {}
    map<char,Pattern> general;
    List witnesses;
    size_t joins=0, logical=0, identities=0;

    struct Cost {uint64_t fixed,leaves,inductions,wrapper;};
    map<char,Cost> costs;
    unordered_map<Id,Count> paired;
    Count extra=0,indExtra=0,matched=0;

    // Validate a use of the paired block by structural descent. The two
    // signs have the same length. The checked wrapper has exactly one
    // occurrence of its weight, however large the number of layers.
    Count charge(Id f){
        f=abs(f);
        auto it=paired.find(f);
        if(it!=paired.end())return it->second;
        auto g=node(f);
        Count n;
        switch(g.op){
            case '<':case '=':case 'R':return 1;
            case 'E':n=plus_count(2,charge(g.b));break;
            case '|':n=plus_count(5,plus_count(charge(g.a),charge(g.b)));break;
            case 'S':case 'G':{
                Id body=fields.at(g.a)[9];
                require(abs(body)<f && node(body).small,"non-decreasing graph recursion");
                n=plus_count(costs.at(g.op).wrapper,charge(body));
                break;
            }
            default:throw runtime_error("paired proof of a nonformula");
        }
        return paired.emplace(f,n).first->second;
    }

    void inference(const Row& row) override {
        Verifier::inference(row);
        if(row.op=="eq" || row.op=="id"){
            Id f=F(row.data.back());
            extra=plus_count(extra,charge(f)-1);
        }
    }

    void prepare(const string& dir,const string& path){
        Bits taken;
        // Use variables outside the whole body, including its bound names.
        ifstream source(path);
        string line;
        while(getline(source,line))if(line.size()>1 && line[0]=='v'){
            Row row;
            row.parse(line);
            row.arity(1);
            taken.set(row.data[0]);
        }
        require(source.eof() && !source.bad(),"body scan");
        for(char kind:{'S','G'}){
            auto& c=costs[kind];
            ifstream data(dir+"/"+kind+".counts");
            require(bool(data>>c.fixed>>c.leaves>>c.inductions>>c.wrapper),"missing program counts");
            read_pattern(kind,dir+"/"+kind+".closed");
            general.emplace(kind,move(validated.at(kind)));
            validated.erase(kind);
            read_pattern(kind,dir+"/"+kind+".open");
            taken|=validated.at(kind).reserved;
        }
        auto fresh=[&](){
            size_t j=0;
            while(j<taken.size() && taken.test(j))++j;
            require(j<taken.size(),"no fresh variable");
            taken.set(j);
            return int(j);
        };
        for(int j=0;j<32;++j)witnesses.push_back(name(fresh()));
        map<int,int> rename;
        for(auto& [kind,p]:general){
            p.reserved.reset();
            for(auto& step:p.code){
                require(step.op!='a',"numerical hole in universal conclusion");
                if(step.op!='v')continue;
                int& x=step.args[0];
                if(!rename.count(x))rename[x]=fresh();
                x=rename.at(x);
                p.reserved.set(x);
            }
        }
    }

    int add_input(List s){
        sort(s.begin(),s.end());
        sequents.push_back(move(s));
        return int(sequents.size()-1);
    }
    int infer(string_view op,List premises,initializer_list<Id> operands){
        Row row;
        row.op=op;
        row.data=move(premises);
        for(Id f:operands){
            expr.push_back(f);
            row.data.push_back(int(expr.size()-1));
        }
        Verifier::inference(row);
        return int(sequents.size()-1);
    }

    // Derive -a,b. At equal subformulas use the checked paired identity
    // block (its recursion is over the entire expanded formula). Here we
    // must open every connective at which the two formulas still differ.
    int bridge(Id a,Id b){
        if(a==b){
            matched=plus_count(matched,charge(a));
            ++identities;
            return add_input({-a,a});
        }
        if(a<0 && b<0)return bridge(-b,-a);
        require(a>0 && b>0,"binder match polarity");
        auto l=node(a),r=node(b);
        require(l.op==r.op,"binder match constructor");
        if(l.op=='|'){
            int p=bridge(l.a,r.a);
            int q=bridge(l.b,r.b);
            int u=infer("w",{p},{r.b});
            int v=infer("w",{q},{r.a});
            int m=infer("or",{u},{r.a,r.b});
            int n=infer("or",{v},{r.a,r.b});
            return infer("and",{m,n},{-l.a,-l.b});
        }
        require(l.op=='E',"unmatched literal or graph");
        Id z=0;
        for(Id w:witnesses)if(!occurs(w,a) && !occurs(w,b)){z=w;break;}
        require(z,"binder match freshness");
        int p=bridge(sub(l.b,l.a,z),sub(r.b,r.a,z));
        int e=infer("ex",{p},{r.a,r.b,z});
        return infer("all",{e},{l.a,-l.b,z});
    }

    Id instantiate(char kind,const array<Id,9>& args) override {
        Id closed=fill(kind,general.at(kind),args);
        Id target=Verifier::instantiate(kind,args);
        size_t before=steps, proofs=sequents.size(), terms=expr.size();
        // Port 1 is the proved end of the register program after replacing
        // its binary letter with this bounded weight. Nothing else is used
        // from that derivation. Every use is local to this invocation.
        int lemma=add_input({closed});
        Id raw=closed;
        array<pair<Id,Id>,6> strip;
        for(int j=0;j<6;++j){
            auto e=node(raw);
            require(raw<0 && e.op=='E',"missing universal quantifier");
            strip[j]={e.a,e.b};
            raw=-sub(e.b,e.a,args[j]);
        }
        matched=0;
        int p=bridge(raw,target);
        require(plus_count(matched,steps-before)==charge(raw) && charge(raw)==charge(target),
                "paired derivation length");
        const auto& c=costs.at(kind);
        Count head=plus_count(c.fixed,times_count(c.leaves,charge(args[8])));
        // One existing body step is replaced by the program, an alpha
        // conversion, six existential introductions and one cut.
        extra=plus_count(extra,plus_count(head,plus_count(charge(raw),6)));
        indExtra=plus_count(indExtra,c.inductions);
        for(int j=5;j>=0;--j)p=infer("ex",{p},{strip[j].first,strip[j].second,args[j]});
        p=infer("cut",{lemma,p},{closed});
        require(proof(p)==List{target},"wrong specialization");
        logical+=steps-before;
        joins++;
        // Discard private addresses before inserting the proved singleton
        // under the next number in the main proof.
        steps=before;
        sequents.resize(proofs);
        expr.resize(terms);
        return target;
    }
};

int main(int argc,char** argv){
    try{
        bool wphp=argc==5 && string_view(argv[4])=="--wphp";
        require(argc==4 || wphp,"usage: link exports goal body [--wphp]");
        Link checker(wphp);
        checker.prepare(argv[1],argv[3]);
        Id goal=checker.read(argv[2]);
        require(goal==(wphp?checker.wphp():checker.unbounded()),"wrong final goal");
        checker.read(argv[3],goal);
        if(!wphp){
            require(checker.proof(616353)==List{checker.bound()},"missing a^11 bound");
            require(checker.proof(616350)==List{checker.both(checker.bound(),goal)},"joint theorem missing");
        }
        require(checker.joins==checker.shorts+checker.wides,"missing cut");
        cout<<"OK  "<<(wphp?"WPHP":"arithmetic primes and a^11 bound")
            <<", "<<checker.steps<<" body inferences, "<<checker.ind<<" body inductions\n"
            <<"OK  "<<checker.shorts<<" short and "<<checker.wides
            <<" wide specializations, "<<6*checker.joins<<" quantifier steps and "
            <<checker.joins<<" cuts, "<<checker.logical<<" explicit linking steps in all, "
            <<checker.identities<<" paired identity blocks\n";
        cout<<"Numbered expansion: "<<digits(plus_count(checker.steps,checker.extra))
            <<" primitive inferences, "<<digits(plus_count(checker.ind,checker.indExtra))
            <<" bounded inductions (calculated)\n";
    }catch(const exception& e){cerr<<"REJECT  "<<e.what()<<'\n';return 1;}
}

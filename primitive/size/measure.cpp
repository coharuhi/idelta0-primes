// Read the temporary native-endian trace emitted by trace.py. Diagnostic only.
// Compile with g++ -O3 -std=c++17 measure.cpp -lgmpxx -lgmp -o measure
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <deque>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
#include <gmpxx.h>
using namespace std;
using U=uint32_t;
using Wide=uint64_t;
void require(bool ok){if(!ok)throw runtime_error("invalid trace");}
U words[1<<16];
size_t pos=0,available=0;
U readWord(){
    if(pos==available){
        auto bytes=fread(words,1,sizeof(words),stdin);
        require(bytes>0&&bytes%sizeof(U)==0);
        pos=0;
        available=bytes/sizeof(U);
    }
    return words[pos++];
}

// Intern equal sizes to keep the memory per syntax node low.
// The hash is only a bucket selector. Equality uses every digit.
struct Sizes {
    struct Entry {mpz_class value; U next;};
    deque<Entry> data{{0,0}};
    vector<U> buckets=vector<U>(1<<23);
    U intern(const mpz_class& v){
        const auto n=v.get_mpz_t();
        Wide h=0;
        for(size_t j=0;j<mpz_size(n);j++){
            h=(h+mpz_getlimbn(n,j))*0x9e3779b97f4a7c15ULL;
            h^=h>>29;
        }
        h*=0x9e3779b97f4a7c15ULL;
        U& head=buckets[h>>41];
        for(U p=head;p;p=data[p].next)if(data[p].value==v)return p;
        data.push_back({v,head});
        return head=data.size()-1;
    }
    const mpz_class& operator[](U key)const{return data.at(key).value;}
} sizes;

struct Expr {U key,rank;};
deque<Expr> syntax(1);
const Expr& at(U e){require(e>=2);return syntax.at(e/2);}
const mpz_class& cost(U e){return sizes[at(e).key];}
struct Peak {
    mpz_class value=-1;
    Wide step=0;
    U rank=0;
    void see(const mpz_class& n,Wide i,U r){
        if(n>value){value=n;step=i;rank=r;}
    }
    void show(const char* label)const{
        if(value>=0)cout<<label<<" "<<value<<" at "<<step<<" rank "<<rank<<"\n";
    }
};
struct Proof {mpz_class symbols,steps;};

int main(int argc,char** argv){
    setvbuf(stdin,nullptr,_IOFBF,1024*1024);
    string mode=argc==1?"full":argv[1];
    bool rel=mode=="R", flat=mode=="flat";
    require(mode=="full"||rel||flat);
    cout<<"mode "<<mode<<"\n";
    deque<Proof> proof(1);
    Peak term,formula,matrix,cut,axiom,sequent;
    Wide steps=0,occurrences=0,inductions=0;
    U rank=0,indRank=0;
    mpz_class n,s,total=0;
    for(;;){
        U tag=readWord();
        if(tag<128){
            U x=readWord(),y=readWord(),r=0;
            bool leaf=tag=='0'||tag=='1'||tag=='v';
            bool isTerm=leaf||tag=='+'||tag=='*';
            n=rel?(tag=='R'):1;
            if(!leaf){
                r=max(at(x).rank,at(y).rank)+(tag=='E');
                if(!(isTerm&&flat)){
                    n+=cost(x);
                    n+=cost(y);
                    if(!rel)n+=(x&1)+(y&1);
                }
            }
            if(isTerm)term.see(n,syntax.size(),r);
            syntax.push_back({sizes.intern(n),r});
            continue;
        }
        if(tag==128){
            deque<Proof> next(1);
            for(U k=readWord();k;k--)next.push_back(proof.at(readWord()));
            next.swap(proof);
            continue;
        }
        if(tag==129){
            const auto& end=proof.at(readWord());
            require(pos==available&&getchar()==EOF&&!ferror(stdin));
            cout<<"interned "<<syntax.size()-1<<" inferences "<<steps<<" inductions "<<inductions
                <<" occurrences "<<occurrences<<"\n"
                <<"maximum_rank "<<rank<<" maximum_matrix_rank "<<indRank<<"\n";
            term.show("term_intern_index");
            matrix.show("matrix");
            axiom.show("induction_axiom");
            cut.show("cut");
            formula.show("formula");
            sequent.show("sequent");
            cout<<"all_sequents "<<total<<"\n"
                <<"tree_inferences "<<end.steps<<"\n"
                <<"tree_sequents "<<end.symbols<<"\n";
            return 0;
        }
        U flags=tag-130;
        require(flags<=2||flags==4||flags==10);
        ++steps;
        if(steps%5000000==0)cerr<<steps<<" inferences, "<<syntax.size()-1<<" objects, "
            <<sizes.data.size()-1<<" distinct costs\n";
        Proof p;
        p.steps=1;
        for(U k=flags&3;k;k--){
            const auto& prev=proof.at(readWord());
            p.steps+=prev.steps;
            p.symbols+=prev.symbols;
        }
        if(flags&12){
            U e=readWord();
            n=cost(e);
            if(!rel)n+=e&1;
            if(flags&4){
                ++inductions;
                indRank=max(indRank,at(e).rank);
                matrix.see(n,steps,at(e).rank);
            }else cut.see(n,steps,at(e).rank);
        }
        s=0;
        U len=readWord(),lineRank=0;
        occurrences+=len;
        for(U k=0;k<len;k++){
            U e=readWord();
            const auto& v=cost(e);
            lineRank=max(lineRank,at(e).rank);
            if(!rel&&(e&1)){
                n=v+1;
                s+=n;
                formula.see(n,steps,at(e).rank);
            }else{
                s+=v;
                formula.see(v,steps,at(e).rank);
            }
        }
        rank=max(rank,lineRank);
        if(flags&4){require(len==1);axiom.see(s,steps,lineRank);}
        sequent.see(s,steps,lineRank);
        total+=s;
        p.symbols+=s;
        proof.push_back(move(p));
    }
}

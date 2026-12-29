// Read the packed fragments with a single 0xff record separator after
// each one. Count proof paths and inspect induction syntax. This tool
// is a measurement instrument, with no authority to accept a proof.
#define main filter_main
#include "shrink.cpp"
#undef main
#include <deque>
#include <array>
#include <iostream>

using U=uint32_t;
using Wide=uint64_t;
void check(bool b){if(!b)throw runtime_error("invalid input to profile");}

// Count all nodes when copying each use of a proof. This includes
// both branches of a repeated premise, and counts an axiom as one.
// Base 10^9, overflow checked. The stream need never be unfolded.
struct Proof {
    static constexpr U base=1000000000;
    array<U,24> digit{1};
    U depth=1;
    void use(const Proof& p){
        U carry=0;
        for(unsigned j=0;j<digit.size();++j){
            U v=digit[j]+p.digit[j]+carry;
            carry=v>=base;
            digit[j]=v-carry*base;
        }
        check(!carry);
        depth=max(depth,p.depth+1);
    }
    void print()const{
        int i=int(digit.size())-1;
        while(i>0 && digit[i]==0)--i;
        cout<<digit[i];
        while(i>0)cout<<to_string(digit[--i]+base).substr(1);
        cout<<endl;
    }
};
struct Expr {
    U exists=0,all=0;
    U rank:31;
    U relation:1;
    Expr():rank(0),relation(0){}
    void include(const Expr& p){
        exists=max(exists,p.exists);all=max(all,p.all);rank=max(U(rank),U(p.rank));relation|=p.relation;
    }
    U runs()const{return max(exists,all);}
};

int main(){
    setvbuf(stdin,nullptr,_IOFBF,1024*1024);
    deque<Expr> syntax(1);
    deque<Proof> lines(1);
    auto expr=[&](int i){
        check(i);
        Expr r=syntax.at(abs(i));
        if(i<0)swap(r.exists,r.all);
        return r;
    };
    U steps=0,chunk=0,total=0;
    Expr maxInd,allSyntax,indWith,indWithout,maxCut;
    U relInd=0,relCut=0;
    Proof last;
    bool ended=false;
    vector<int> fields;
    while(true){
        int byte=getchar_unlocked();if(byte==EOF)break;
        check(!ended&&ungetc(byte,stdin)!=EOF);
        ++chunk;
        I start=get(),p=get(),n=start;
        check(n+1==I(syntax.size())&&p+1==I(lines.size()));
        Expr observed;
        U inductions=0,before=steps;
        while(true){
            int op=getchar_unlocked();
            if(op==255)break;
            check(!ended&&op>=0&&op<24);
            int k=table[op].args;
            if(k<0)k=get();
            fields.resize(k);
            for(int j=0;j<k;j++){
                bool proof=j<table[op].proofs||op==22;
                I z=get(),mode=(z>>1)%3,d=z/6;
                I v=mode==0?d:mode==1?(proof?0:start)+d:(proof?p:n)-d;
                check(v>=0&&v<1073741824);
                fields[j]=z&1?-v:v;
            }
            if(op<10){
                Expr e;
                if(op==7)e.relation=1;
                if(op==8){e=expr(fields[0]);e.include(expr(fields[1]));}
                if(op==9){
                    e=expr(fields[1]);
                    ++e.rank;
                    e.exists=max(e.exists,e.all+1);
                }
                allSyntax.include(e);
                syntax.push_back(e);++n;
            }else if(op==22){
                deque<Proof> next(1);
                for(int j:fields){check(j>0);next.push_back(lines.at(j));}
                lines.swap(next);p=k;
            }else if(op==23){
                check(fields[0]>0);last=lines.at(fields[0]);ended=true;
            }else{
                if(op==14){
                    Expr f=expr(fields[1]);
                    if(f.relation){indWith.include(f);++relInd;}
                    else indWithout.include(f);
                    observed.include(f);
                    ++inductions;
                }
                if(op==17){
                    Expr g=expr(fields[2]);
                    maxCut.include(g);
                    if(g.relation)++relCut;
                }
                Proof r;
                for(int j=0;j<table[op].proofs;j++){
                    check(fields[j]>0);
                    r.use(lines.at(fields[j]));
                }
                lines.push_back(r);++p;++steps;
            }
        }
        total+=inductions;maxInd.include(observed);
        cout<<chunk<<" "<<steps-before<<" "<<n-start<<" "<<inductions<<" "
            <<observed.rank<<" "<<observed.runs()<<endl;
    }
    check(ended&&!ferror(stdin));
    cout<<"inferences "<<steps<<" inductions "<<total<<" declarations "<<syntax.size()-1<<endl;
    cout<<"matrix rank "<<maxInd.rank<<" alternating runs "<<maxInd.runs()<<endl;
    cout<<"declared rank "<<allSyntax.rank<<" alternating runs "<<allSyntax.runs()<<endl;
    cout<<"depth "<<last.depth<<endl;
    cout<<"matrices using R "<<relInd<<" rank "<<indWith.rank<<" runs "<<indWith.runs()<<endl;
    cout<<"matrices without R "<<total-relInd<<" rank "<<indWithout.rank<<" runs "<<indWithout.runs()<<endl;
    cout<<"cuts using R "<<relCut<<endl;
    cout<<"all cuts rank "<<maxCut.rank<<" runs "<<maxCut.runs()<<endl;
    cout<<"unfolded ";last.print();
}

// Remove material not reachable from end. This is a proof writer only.
// Read or write one binary fragment between xz filters, using shrink's codec.
#define main oldmain
#include "shrink.cpp"
#undef main
#include <fstream>
#include <array>
#include <deque>
#include <iostream>
using U=uint32_t;
using Word=uint64_t;
void need(bool x){if(!x)throw runtime_error("invalid intermediate data");}

struct Marks {
    vector<Word> bits;
    vector<U> base;
    void size(U n){bits.resize(1+n/64);}
    bool has(U n)const{return (bits.at(n/64)>>(n%64))&1;}
    void mark(U n){if(n)bits.at(n/64)|=Word(1)<<(n%64);}
    void number(){
        U m=0;base.clear();
        for(Word v:bits){base.push_back(m);m+=__builtin_popcountll(v);}
    }
    U rank(U n)const{
        return base.at(n/64)+__builtin_popcountll(bits.at(n/64)&(~Word(0)>>(63-n%64)));
    }
    void save(string file)const{
        ofstream out(file,ios::binary);
        out.write((char*)bits.data(),bits.size()*sizeof(Word));
        out.close();need(!out.fail());
    }
    void load(string file){
        ifstream in(file,ios::binary|ios::ate);need(in.good());
        bits.resize(size_t(in.tellg())/sizeof(Word));
        in.seekg(0);in.read((char*)bits.data(),bits.size()*sizeof(Word));need(in.good());
    }
};

// Proof indices count all ordinary inferences and all entries in keep lists
// within this fragment. Each keep element has one predecessor.
struct Reader {
    U start=get(), initial=get(), ns=start, pos=initial, epoch=0;
    int op;
    vector<int> fields;
    bool proof(int i)const{return i<table[op].proofs||op==22;}
    bool literal(int i)const{return op==2||(op==13 && i==0);}
    ifstream rules;
    vector<U> replacements;
    U step=0;
    array<U,2> redirect{};
    void fetch(){
        rules.read((char*)redirect.data(),sizeof(redirect));
        if(!rules){need(rules.eof()&&rules.gcount()==0);redirect={};}
    }
    Reader(string path){
        rules.open(path,ios::binary);
        if(rules)fetch();
        replacements.resize(initial+1);
    }
    void apply(){
        if(op<10)return;
        for(int i=0;i<int(fields.size());i++)if(proof(i)){
            int a=fields[i];
            need(a>0&&unsigned(a)<replacements.size());
            if(replacements[a])fields[i]=replacements[a];
        }
        if(op==22){replacements.assign(1+fields.size(),0);return;}
        if(op==23)return;
        ++step;
        U ref=0;
        if(redirect[0]==step){
            ref=redirect[1];
            need(ref&&ref<replacements.size());
            if(replacements[ref])ref=replacements[ref];
            fetch();
        }
        replacements.push_back(ref);
    }
    bool read(){
        op=getchar_unlocked();if(op==EOF)return false;
        need(op>=0&&op<24);
        int k=table[op].args;
        if(k<0)k=get();
        fields.resize(k);
        for(int j=0;j<k;j++){
            I u=get(),mode=(u>>1)%3,d=u/6;
            I lo=proof(j)?0:start,hi=proof(j)?pos-epoch:ns;
            I v=mode==0?d:mode==1?lo+d:hi-d;
            need(v>=0&&v<1073741824);
            fields[j]=u&1?-v:v;
        }
        apply();
        return true;
    }
    void advance(){
        if(op<10)++ns;
        else if(op==22){epoch=pos;pos+=fields.size();}
        else if(op!=23)++pos;
    }
};

struct Expr {U x,y;};
void mark(string dir,string key){
    Reader r(dir+key+".aliases");
    // In reverse, every line needs a list of predecessor numbers.
    // The top bit distinguishes syntax, the next bit ends a list.
    // A copy in a keep list requires just one word.
    deque<U> edges;
    const U decl=U(1)<<31,last=U(1)<<30;
    auto edge=[&](U i,bool s,bool final){
        need(i>0&&i<last);
        edges.push_back(i|(s?decl:0)|(final?last:0));
    };
    deque<Expr> syntax(1);
    Marks sc,pc;
    U end=0;
    while(r.read()){
        need(!end);
        auto &a=r.fields;
        if(r.op<10){
            Expr e{};
            if(r.op>=3)e={unsigned(abs(a[0])),unsigned(abs(a[1]))};
            syntax.push_back(e);
        }else if(r.op==22){
            for(int i:a){
                need(i>0&&i<=int(r.pos-r.epoch));
                edge(r.epoch+i,false,true);
            }
        }else if(r.op==23)end=r.epoch+a[0];
        else{
            need(!a.empty());
            for(int j=0;j<int(a.size());j++){
                if(r.proof(j))edge(r.epoch+a[j],false,j==0);
                else if(!r.literal(j))edge(abs(a[j]),true,j==0||(r.op==13&&j==1));
            }
        }
        r.advance();
    }
    need(!ferror(stdin));
    pc.size(r.pos);
    if(end){pc.mark(end);sc.size(r.ns);}
    else{
        sc.load(dir+"syntax.bin");
        ifstream in(dir+"needed");
        U n,p;in>>n>>p;
        need(in&&n==r.ns&&p==r.pos-r.epoch);
        for(U j;in>>j;)pc.mark(r.epoch+j);
        need(in.eof());
    }
    uint64_t saved=0;
    for(U i=r.pos;i>r.initial;--i){
        bool used=pc.has(i);
        if(used)++saved;
        U ref;
        do {
            need(!edges.empty());
            ref=edges.back();edges.pop_back();
            if(!used)continue;
            U n=ref&(last-1);
            if(ref&decl){need(n<=r.ns);sc.mark(n);}
            else{need(n<i);pc.mark(n);}
        }while(!(ref&last));
    }
    need(edges.empty());
    U count=0;
    for(U n=r.ns;n>r.start;--n){
        if(!sc.has(n))continue;
        ++count;
        Expr e=syntax[n-r.start];
        need(e.x<n&&e.y<n);sc.mark(e.x);sc.mark(e.y);
    }
    pc.save(dir+key+".bin");
    sc.save(dir+"syntax.bin");
    ofstream needs(dir+"needed");
    needs<<r.start<<" "<<r.initial<<"\n";
    for(U j=1;j<=r.initial;++j)if(pc.has(j))needs<<j<<"\n";
    ofstream before(dir+key+".refs");
    for(U j=1;j<=r.start;++j)if(sc.has(j))before<<j<<"\n";
    cerr<<"marked "<<key<<" syntax "<<count<<"/"<<r.ns-r.start
        <<" steps including copies "<<saved<<"/"<<r.pos-r.initial<<endl;
    before.close();needs.close();need(before&&needs);
}

struct Writer {
    U start,ns,p;
    void field(bool proof,int x){
        I lo=proof?0:start,hi=proof?p:ns,z=abs(x),mode=0,d=z;
        if(z>=lo&&z-lo<d){d=z-lo;mode=1;}
        if(z<=hi&&hi-z<d){d=hi-z;mode=2;}
        put((d*3+mode)*2+(x<0));
    }
};
void rewrite(string dir,string key){
    Marks sc,pc;
    sc.load(dir+"syntax.bin");pc.load(dir+key+".bin");
    sc.number();pc.number();
    Reader r(dir+key+".aliases");
    Writer w{sc.rank(r.start),sc.rank(r.start),pc.rank(r.initial)};
    put(w.start);put(w.p);
    if(r.start){
        ifstream refs(dir+key+".refs");
        vector<U> names;
        for(U i;refs>>i;){need(sc.has(i));names.push_back(sc.rank(i));}
        need(refs.eof());
        ofstream out(dir+key+".hint");
        out<<w.start<<" "<<names.size();
        for(U v:names)out<<" "<<v;
        out<<endl;need(out.good());
    }
    size_t kept=0,total=0;
    while(r.read()){
        bool keep=r.op==22;
        bool declaration=r.op<10;
        bool end=r.op==23;
        if(!declaration&&!keep&&!end)++total;
        bool emit=keep||end||(declaration?sc.has(r.ns+1):pc.has(r.pos+1));
        if(emit){
            putchar_unlocked(r.op);
            U used=0;
            if(keep){
                used=pc.rank(r.pos+r.fields.size())-pc.rank(r.pos);
                put(used);
            }
            for(int j=0;j<int(r.fields.size());j++){
                if(keep&&!pc.has(r.pos+j+1))continue;
                int x=r.fields[j];
                if(r.proof(j)){
                    need(x>0 && pc.has(r.epoch+x));
                    w.field(true,pc.rank(r.epoch+x)-pc.rank(r.epoch));
                }else if(r.literal(j))w.field(false,x);
                else{
                    need(sc.has(abs(x)));
                    w.field(false,int(sc.rank(abs(x)))*(x<0?-1:1));
                }
            }
            if(declaration)++w.ns;
            else if(keep)w.p=used;
            else if(!end){++w.p;++kept;}
        }
        r.advance();
    }
    need(!ferror(stdin)&&fflush(stdout)==0&&w.ns==sc.rank(r.ns));
    cerr<<"kept "<<key<<" "<<kept<<" of "<<total<<" inferences, through declaration "<<w.ns<<"\n";
}
int main(int argc,char **argv){
    if(argc!=4)return 2;
    string d=string(argv[2])+"/";
    if(string(argv[1])=="mark")mark(d,argv[3]);
    else if(string(argv[1])=="rewrite")rewrite(d,argv[3]);
    else return 2;
}

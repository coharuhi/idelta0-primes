// Lossless transport for two LK files sharing a long sequence of opcodes.
// This program does no proof checking. Both reconstructed files are checked
// independently from scratch. See verify_full.py.
#include <charconv>
#include <deque>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <string_view>
#include <unordered_map>
#include <vector>
using namespace std;

static void ensure(bool ok,const char* why){if(!ok)throw runtime_error(why);}
static string_view op(const string& s){return string_view(s).substr(0,s.find(' '));}
static bool syntax(string_view k){
    return k.size()==1 && string_view("01v+*=<RSG|E").find(k)!=string_view::npos;
}
struct Addresses{
    vector<int> nodes{0},proofs{0};
    int n=0,p=0;
    void deleted(const string& old){
        auto k=op(old);
        if(syntax(k))nodes.push_back(0);
        else if(k=="keep"){proofs.assign(1,0);for(char c:old)if(c==' ')proofs.push_back(int(proofs.size()));}
        else proofs.push_back(0);
    }
    void added(const string& line){
        auto k=op(line);
        if(syntax(k))n++;
        else if(k=="keep"){p=0;for(char c:line)if(c==' ')p++;}
        else p++;
    }
    void linked(const string& old,const string& line){
        auto a=op(old),b=op(line);
        deleted(old);added(line);
        if(syntax(a)&&syntax(b))nodes.back()=n;
        if(!syntax(a)&&!syntax(b)&&a!="keep"&&b!="keep")proofs.back()=p;
    }
    string predict(const string& old) const{
        string_view k=op(old);
        if(k=="v" || k=="0" || k=="1")return old;
        int refs=(k=="keep")?int(proofs.size()):(k=="and"||k=="cut")?2:
            (k=="or"||k=="ex"||k=="all"||k=="c"||k=="w"||k=="end")?1:0;
        string s(k);
        const char* end=old.data()+old.size();
        const char* cur=old.data()+k.size();
        for(int i=0;cur!=end;i++){
            int v=0;
            ensure(*cur==' ',"invalid base");
            auto parsed=from_chars(cur+1,end,v);
            ensure(parsed.ec==errc() && v>-2000000000,"invalid argument");
            cur=parsed.ptr;
            if(k!="pa"||i){
                auto& map=i<refs?proofs:nodes;
                v=v<0?-map.at(-v):map.at(v);
            }
            s.push_back(' ');
            char buf[24];
            s.append(buf,to_chars(buf,buf+sizeof buf,v).ptr);
        }
        return s;
    }
};

static int number(const string& line){
    int n=0; auto end=line.data()+line.size();
    auto val=from_chars(line.data()+1,end,n);
    ensure(val.ec==errc()&&val.ptr==end&&n>0,"invalid run");
    return n;
}
static void unpack(istream& base,istream& changes,ostream& out){
    Addresses map;
    string inst,row;
    auto read=[&](){ensure(bool(getline(base,row)),"short base");};
    while(getline(changes,inst)){
        ensure(inst.size()>=2,"truncated instruction");
        switch(inst[0]){
            case '+':row=inst.substr(1);map.added(row);out<<row<<'\n';break;
            case '-':for(int n=number(inst);n--;){read();map.deleted(row);}break;
            case '!':{
                read();string literal=inst.substr(1);
                map.linked(row,literal);out<<literal<<'\n';break;
            }
            case '=':for(int n=number(inst);n--;){
                read();out<<map.predict(row)<<'\n';map.linked(row,row);
            }break;
            default:throw runtime_error("unknown change");
        }
    }
    ensure(changes.eof()&&!getline(base,row)&&base.eof(),"leftover input");
}

// Finding runs affects only compression. A literal can always be used
// if a predicted line differs in even one character.
struct Queue{
    istream& in;
    deque<string> data;
    explicit Queue(istream& f):in(f){}
    bool fill(size_t count){
        string s;
        while(data.size()<count && getline(in,s))data.push_back(move(s));
        return data.size()>=count;
    }
    string pop(){string s=move(data.front());data.pop_front();return s;}
    string key(int i)const{
        string result;
        for(int j=0;j<20;j++){result+=op(data[i+j]);result+=',';}
        return result;
    }
};
static pair<int,int> align(Queue& a,Queue& b){
    // True gaps occur at the replacement of an R atom or the derivation
    // of identity and equality for its new, compound body.
    constexpr int width=20;
    for(int look:{48,384,4096,32768}){
        a.fill(look+width);b.fill(look+width);
        int x=int(a.data.size())-width,y=int(b.data.size())-width;
        if(x<0||y<0)break;
        unordered_map<string,int> keys;
        for(int i=0;i<=min(x,look);i++)keys.emplace(a.key(i),i);
        int best=2*look+1,u=-1,v=-1;
        for(int i=0;i<=min(y,look)&&i<best;i++){
            auto it=keys.find(b.key(i));
            if(it!=keys.end()&&i+it->second<best){
                u=it->second;v=i;best=u+v;
            }
        }
        if(u>=0&&best>0)return {u,v};
    }
    return {int(a.data.size()>32768?1:a.data.size()),int(b.data.size()>32768?1:b.data.size())};
}
static void pack(istream& base,istream& specialized,ostream& out){
    Queue a(base),b(specialized);
    Addresses map;
    int run=0,explicit_rows=0;
    auto flush=[&](){if(run){out<<"="<<run<<'\n';run=0;}};
    auto append=[&](){auto s=b.pop();out<<"+"<<s<<'\n';map.added(s);explicit_rows++;};
    auto paired=[&](){
        auto old=a.pop(),line=b.pop();
        if(map.predict(old)==line)run++;
        else{flush();out<<"!"<<line<<'\n';explicit_rows++;}
        map.linked(old,line);
    };
    while(a.fill(1)&&b.fill(1)){
        if(op(a.data.front())==op(b.data.front())){paired();continue;}
        flush();
        auto [x,y]=align(a,b);
        int m=min(x,y);
        if(x>m){out<<"-"<<x-m<<'\n';for(int i=m;i<x;i++)map.deleted(a.pop());}
        for(int i=m;i<y;i++)append();
        for(int i=0;i<m;i++)paired();
    }
    flush();
    int skipped=0;
    while(a.fill(1)){a.pop();skipped++;}
    if(skipped)out<<"-"<<skipped<<'\n';
    while(b.fill(1))append();
    cerr<<explicit_rows<<" literal rows\n";
}
int main(int argc,char** argv){
    try{
        ios::sync_with_stdio(false);
        ensure(argc==4,"pack BASE SPECIALIZED or unpack BASE CHANGES to standard output");
        ifstream base(argv[2]),other(argv[3]);
        ensure(base.good()&&other.good(),"cannot read input");
        if(string(argv[1])=="pack")pack(base,other,cout);
        else if(string(argv[1])=="unpack")unpack(base,other,cout);
        else throw runtime_error("unknown mode");
        cout.flush();ensure(cout.good(),"cannot write output");
    }catch(const exception& e){cerr<<e.what()<<'\n';return 1;}
}

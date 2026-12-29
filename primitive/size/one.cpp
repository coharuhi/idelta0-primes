// Count one concrete cut formula directly from the packed declarations.
// This pass does not use either checker or the sequent trace.
#define main filter_main
#include "../../lk/leanless/orbit/shrink.cpp"
#undef main
#include <deque>
#include <gmpxx.h>
#include <iostream>

struct Node {int a,b; char op;};
int main(int argc,char** argv){
    if(argc!=2)return 2;
    int step=stoi(argv[1]),target=0;
    if(step<=0)return 2;
    deque<Node> nodes(1);
    int ordinal=0;
    setvbuf(stdin,nullptr,_IOFBF,1024*1024);
    for(int fragment=1;fragment<=16;fragment++){
        int base=get();
        get(); // Proof reference base is irrelevant for syntax.
        if(base+1!=int(nodes.size()))throw runtime_error("fragment order");
        while(true){
            int op=getchar_unlocked();
            if(op==255)break;
            if(op<0||op>=24)throw runtime_error("opcode");
            int k=table[op].args;
            if(k<0)k=get();
            int pair[2]={};
            for(int j=0;j<k;j++){
                I z=get();
                if((op<3||op>9)&&!(op==17&&j==2))continue;
                int distance=z/6,mode=z/2%3;
                int n=mode==0?distance:mode==1?base+distance:int(nodes.size())-1-distance;
                if(n<=0||n>=int(nodes.size()))throw runtime_error("reference");
                int ref=z&1?-n:n;
                if(op==17){
                    if(ordinal+1==step)target=ref;
                }else pair[j]=ref;
            }
            if(op<10)nodes.push_back({pair[0],pair[1],table[op].tag[0]});
            else if(op<22)++ordinal;
        }
    }
    if(!target||getchar()!=EOF||ferror(stdin))throw runtime_error("cut not found or trailing data");

    // Descend from the specified root. An edge contributes one copy
    // of its child for each copy of the parent, including repeated edges.
    vector<mpz_class*> paths(abs(target)+1);
    paths.back()=new mpz_class(1);
    mpz_class totals[128];
    totals['-']=target<0;
    int reached=0;
    for(int i=abs(target);i>0;i--){
        auto p=paths[i];
        if(!p)continue;
        ++reached;
        const auto& node=nodes[i];
        totals[int(node.op)]+=*p;
        for(int ref:{node.a,node.b})if(ref){
            if(ref<0)totals['-']+=*p;
            auto& prev=paths[abs(ref)];
            if(!prev)prev=new mpz_class(*p);
            else *prev+=*p;
        }
        delete p;
    }
    cout<<"cut "<<target<<" inference "<<step<<" reachable_declarations "<<reached<<"\n";
    mpz_class sum=0;
    for(char c:string("v01+*=<R|E-")){
        cout<<c<<" "<<totals[int(c)]<<"\n";
        sum+=totals[int(c)];
    }
    cout<<"symbols "<<sum<<"\n";
}

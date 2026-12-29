// Read each packed fragment without retaining formulas. This reports
// counts only. Neither type checking nor inference checking takes place.
#define main filter_main
#include "shrink.cpp"
#undef main
int main(int argc,char **argv){
    setvbuf(stdin,nullptr,_IOFBF,1024*1024);
    long long n[24]={},copies=0,steps=0,forms=0,big=0;
    for(int f=1;f<argc;f++){
        // Each stream has its own two starting counters.
        if(!freopen(argv[f],"rb",stdin))return 2;
        get();get();
        int tag;
        while((tag=getchar_unlocked())!=EOF){
            if(tag>=24)return 2;
            ++n[tag];
            auto k=table[tag].args;
            if(k<0){
                k=get();copies+=k;big=max(big,(long long)k);
            }
            if(tag<10)++forms;
            if(tag>=10&&tag<22)++steps;
            for(int j=0;j<k;j++)get();
        }
    }
    for(int i=0;i<24;i++)printf("%-10s %12lld\n",table[i].tag,n[i]);
    printf("syntax     %12lld\ninferences %12lld\ncopies     %12lld\nmax_keep   %12lld\n",forms,steps,copies,big);
}

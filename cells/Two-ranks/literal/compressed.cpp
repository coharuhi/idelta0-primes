// Optional Linux transport for flatcheck.cpp. Read a single Zstandard
// frame in process when a large pipe is slow. The independent alternative
// is to compile flatcheck.cpp directly and use zstd -dc or another decoder.
#include <zstd.h>
#include <array>
#define main check_literal_stream
#include "flatcheck.cpp"
#undef main

struct Reader {
    ZSTD_DStream* d=ZSTD_createDStream();
    FILE* file=nullptr;
    array<char,131072> next{};
    ZSTD_inBuffer in={next.data(),0,0};
    bool done=false;
    static ssize_t read(void* c,char* data,size_t n){
        auto r=static_cast<Reader*>(c);
        ZSTD_outBuffer out={data,n,0};
        while(!r->done&&out.pos<n){
            if(r->in.pos==r->in.size){
                r->in.pos=0;
                r->in.size=fread(r->next.data(),1,r->next.size(),r->file);
                if(!r->in.size)return -1;
            }
            size_t k=ZSTD_decompressStream(r->d,&out,&r->in);
            if(ZSTD_isError(k))return -1;
            if(k==0){
                r->done=true;
                if(r->in.pos!=r->in.size || fgetc(r->file)!=EOF || ferror(r->file))return -1;
            }
        }
        return out.pos;
    }
};
int main(int argc,char** argv){
    if(argc!=3){fprintf(stderr,"usage: compressed GOAL PROOF.zst\n");return 2;}
    static Reader r;
    if(!r.d||ZSTD_isError(ZSTD_initDStream(r.d)))return 2;
    r.file=fopen(argv[2],"rb");
    if(!r.file)return 2;
    stdin=fopencookie(&r,"rb",{Reader::read,nullptr,nullptr,nullptr});
    static char buffer[1<<21];
    if(!stdin||setvbuf(stdin,buffer,_IOFBF,sizeof buffer))return 2;
    int status=check_literal_stream(2,argv);
    if(!r.done||ferror(stdin))status=1;
    fclose(stdin);fclose(r.file);ZSTD_freeDStream(r.d);
    return status;
}

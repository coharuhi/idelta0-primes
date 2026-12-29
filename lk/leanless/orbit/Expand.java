// Read the numbered fragments from a single proof directory and write
// ordinary ASCII proof lines. Needs xz. There are no logical rules here.
import java.io.*;
import java.nio.file.*;
import java.util.Locale;

class Expand {
    static final String[] tags =
        "0 1 v + * = < R | E id refl eq pa ind w c cut or and all ex keep end".split(" ");
    static final int[] arity = {0,0,1,2,2,2,2,2,2,2, 1,1,4,4,2, 2,2,3,3,4,4,4,-1,1};
    static final byte[] out = new byte[1<<19];
    static int used;
    static final OutputStream dest = new FileOutputStream(FileDescriptor.out);
    static void send() throws IOException {
        dest.write(out,0,used);
        used=0;
    }
    static void put(int b) throws IOException {
        if(used==out.length)send();
        out[used++]=(byte)b;
    }
    static void number(long val,boolean negative) throws IOException {
        if(val<0 || val>Integer.MAX_VALUE)throw new IOException("reference range");
        put(' ');
        if(negative && val!=0)put('-');
        if(used+12>out.length)send();
        int i=used;
        do {
            put((int)('0'+val%10));
            val/=10;
        } while(val!=0);
        for(int j=used-1;i<j;++i,--j){
            byte tmp=out[i];out[i]=out[j];out[j]=tmp;
        }
    }
    static long unsigned(InputStream input) throws IOException {
        long value=0;
        for(int shift=0;shift<42;shift+=7){
            int b=input.read();
            if(b<0)throw new EOFException("integer");
            value|=(long)(b&127)<<shift;
            if(b<128)return value;
        }
        throw new IOException("integer size");
    }
    static void fragment(InputStream in) throws IOException {
        long start=unsigned(in), syntax=start, proofs=unsigned(in);
        for(int op;(op=in.read())!=-1;){
            if(op>=tags.length)throw new IOException("instruction");
            String word=tags[op];
            for(int i=0;i<word.length();++i)put(word.charAt(i));
            long fields=arity[op]<0?unsigned(in):arity[op];
            if(fields>10_000_000)throw new IOException("keep length");
            int refs=switch(word){
                case "cut","and" -> 2;
                case "or","all","ex","w","c","end" -> 1;
                case "keep" -> (int)fields;
                default -> 0;
            };
            for(int i=0;i<fields;++i){
                long n=unsigned(in), offset=n/6;
                long x=switch((int)(n%6)/2) {
                    case 0 -> offset;
                    case 1 -> (i<refs?0:start)+offset;
                    default -> (i<refs?proofs:syntax)-offset;
                };
                number(x,n%2!=0);
            }
            put('\n');
            if(op<10)++syntax;
            else if(word.equals("keep"))proofs=fields;
            else ++proofs;
        }
    }
    public static void main(String[] args) throws Exception {
        if(args.length!=1)throw new IOException("expected proof directory");
        for(int i=1;i<=16;++i){
            Path path=Path.of(args[0],String.format(Locale.ROOT,"%02d.sxz",i));
            Process p=new ProcessBuilder("xz","-dc","--",path.toString())
                .redirectError(ProcessBuilder.Redirect.INHERIT).start();
            try(InputStream in=new BufferedInputStream(p.getInputStream(),1<<19)){
                fragment(in);
            }
            if(p.waitFor()!=0)throw new IOException("xz failed at "+path);
        }
        send();
        dest.flush();
    }
}

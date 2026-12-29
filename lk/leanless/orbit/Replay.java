// Read ordinary LK text with a separate goal. No generator, native extension,
// proof cache on disk, or memory-management hints. Java 21 source-file mode.
import java.io.*;
import java.util.*;

class Replay {
    static void need(boolean b, String reason) {
        if (!b) throw new IllegalArgumentException(reason);
    }
    // A paged array of integers, with a sentinel at zero.
    static class Tape {
        final int[][] pages = new int[1<<14][];
        int size;
        Tape() { add(0); }
        void add(int v) {
            int k=size>>>16;
            if ((size&65535)==0) pages[k]=new int[65536];
            pages[k][size++&65535]=v;
        }
        int get(int i) {
            need(0<=i && i<size,"reference out of range");
            return pages[i>>>16][i&65535];
        }
    }

    // One id per syntactic tree. Negating a formula negates its id.
    // The '#' entries are internal pairs for free-variable sets only.
    static final Tape left=new Tape(), right=new Tape(), free=new Tape(), next=new Tape();
    static byte[][] kinds=new byte[1<<14][];
    static int[] heads=new int[1<<24];
    static int mix(int a,int b,int c) {
        int n=(a*927721+b)*1000003+c;
        n=(n^(n>>>16))*0x7feb352d;
        return n^(n>>>15);
    }
    static int kind(int id) {
        int p=Math.abs(id);
        return kinds[p>>>16][p&65535];
    }
    static int tag(int id) { return Math.abs(kind(id)); }
    static boolean term(int id) {
        return id>0 && switch(tag(id)) {case '0','1','v','+','*' -> true; default -> false;};
    }
    static boolean atom(int id) {return tag(id)=='=' || tag(id)=='<' || tag(id)=='R';}
    static boolean formula(int id) {return atom(id)||tag(id)=='|'||tag(id)=='E';}
    static boolean var(int id) {return id>0 && tag(id)=='v';}
    static int make(int op,int a,int b) {
        int k=mix(a,b,op)&(heads.length-1);
        for(int p=heads[k];p!=0;p=next.get(p))
            if(tag(p)==op && left.get(p)==a && right.get(p)==b) return p;
        int vars=0;
        boolean bounded=true;
        switch(op) {
            case '#': break;
            case 'v':
                need(0<=a && a<8192 && b==0,"name");
                vars=singleton(a);break;
            case '1':case '0':
                need(a==0 && b==0,"constant");break;
            case 'E':
                need(var(a) && formula(b),"quantifier");
                vars=erase(free.get(Math.abs(b)),left.get(a),12);
                bounded=guard(a,b);
                break;
            case '|':
                need(formula(a) && formula(b),"disjunction");
                bounded=kind(a)>0 && kind(b)>0;
                vars=union(free.get(Math.abs(a)),free.get(Math.abs(b)),12);
                break;
            case '+':case '*':case '=':case '<':case 'R':
                need(term(a)&&term(b),"term arguments");
                vars=union(free.get(a),free.get(b),12);
                break;
            default: throw new IllegalArgumentException("operation");
        }
        // Computing the variable set may have inserted other nodes.
        int p=left.size;
        if(p==1 || (p&65535)==0)kinds[p>>>16]=new byte[65536];
        kinds[p>>>16][p&65535]=(byte)(bounded?op:-op);
        left.add(a);right.add(b);free.add(vars);next.add(heads[k]);heads[k]=p;
        if((p&0xffffff)==0) System.err.println(p+" stored nodes including sets");
        return p;
    }

    // Bit vectors with exactly 8192 positions. The last five index bits
    // select a bit within a machine word. A zero subtree is all zero.
    static int fork(int a,int b) {return (a|b)==0?0:make('#',a,b);}
    static int singleton(int x) {
        int r=1<<(x&31);
        for(int j=5;j<=12;j++) r=((x>>j)&1)==0?fork(r,0):fork(0,r);
        return r;
    }
    static int erase(int a,int x,int j) {
        if(a==0)return 0;
        if(j<5)return a & ~(1<<(x&31));
        int l=left.get(a),r=right.get(a);
        return ((x>>j)&1)==0 ? fork(erase(l,x,j-1),r) : fork(l,erase(r,x,j-1));
    }
    static boolean occurs(int x,int f) {
        need(var(x),"variable required");
        int a=free.get(Math.abs(f)),v=left.get(x);
        for(int j=12;j>=5;j--)a=(((v>>j)&1)==0?left:right).get(a);
        return (a&(1<<(v&31)))!=0;
    }
    static final int[] merges=new int[1<<22], subs=new int[1<<22];
    static int union(int a,int b,int j) {
        if(a==b || b==0)return a;
        if(a==0)return b;
        if(j<5)return a|b;
        int k=mix(a,b,j)&(merges.length-4);
        if(merges[k]==a && merges[k+1]==b && merges[k+2]==j)return merges[k+3];
        int r=fork(union(left.get(a),left.get(b),j-1),union(right.get(a),right.get(b),j-1));
        merges[k]=a;merges[k+1]=b;merges[k+2]=j;merges[k+3]=r;return r;
    }
    static boolean guard(int x,int f) {
        if(f>=0 || tag(f)!='|')return false;
        int lt=-left.get(-f);
        return lt>0 && tag(lt)=='<' && left.get(lt)==x && !occurs(x,right.get(lt))
               && kind(right.get(-f))>0;
    }
    static int sub(int f,int x,int t) {
        if(f<0)return -sub(-f,x,t);
        if(f==x)return t;
        if(t==x || !occurs(x,f))return f;
        int k=mix(f,x,t)&(subs.length-4);
        if(subs[k]==f && subs[k+1]==x && subs[k+2]==t)return subs[k+3];
        int op=tag(f),a=left.get(f),b=right.get(f);
        if(op=='E')need(!occurs(a,t),"capture at quantifier");
        else a=sub(a,x,t);
        int r=make(op,a,sub(b,x,t));
        subs[k]=f;subs[k+1]=x;subs[k+2]=t;subs[k+3]=r;return r;
    }

    static final int Z=make('0',0,0), U=make('1',0,0);
    static int add(int a,int b){return make('+',a,b);}
    static int mul(int a,int b){return make('*',a,b);}
    static int eq(int a,int b){return make('=',a,b);}
    static int lt(int a,int b){return make('<',a,b);}
    static int or(int a,int b){return make('|',a,b);}
    static int and(int a,int b){return -or(-a,-b);}
    static int imp(int a,int b){return or(-a,b);}
    static int all(int x,int f){return -make('E',x,-f);}
    static int arithmetic(int n,int a,int b,int c) {
        need(term(a)&&term(b)&&term(c),"arithmetic terms");
        return switch(n) {
            case 1 -> eq(add(a,Z),a);
            case 2 -> eq(add(add(a,b),c),add(a,add(b,c)));
            case 3 -> eq(add(a,b),add(b,a));
            case 4 -> {
                need(var(c)&&!occurs(c,a)&&!occurs(c,b),"fresh difference variable");
                yield imp(lt(a,b),make('E',c,and(lt(c,add(b,U)),eq(add(a,c),b))));
            }
            case 5 -> or(eq(Z,a),lt(Z,a));
            case 6 -> lt(Z,U);
            case 7 -> imp(lt(Z,a),or(eq(U,a),lt(U,a)));
            case 8 -> imp(lt(a,b),lt(add(a,c),add(b,c)));
            case 9 -> eq(mul(a,Z),Z);
            case 10 -> eq(mul(a,U),a);
            case 11 -> eq(mul(mul(a,b),c),mul(a,mul(b,c)));
            case 12 -> eq(mul(a,b),mul(b,a));
            case 13 -> imp(and(lt(a,b),lt(Z,c)),lt(mul(a,c),mul(b,c)));
            case 14 -> eq(mul(a,add(b,c)),add(mul(a,b),mul(a,c)));
            case 15 -> -lt(a,a);
            case 16 -> imp(and(lt(a,b),lt(b,c)),lt(a,c));
            case 17 -> or(lt(a,b),or(eq(a,b),lt(b,a)));
            default -> throw new IllegalArgumentException("axiom number");
        };
    }

    static final int[] empty={};
    static int[] join(int[] a,int[] b) {
        int[] r=Arrays.copyOf(a,a.length+b.length);
        System.arraycopy(b,0,r,a.length,b.length);return r;
    }
    static int[] with(int[] a,int f) {
        int[] r=Arrays.copyOf(a,a.length+1);r[a.length]=f;return r;
    }
    static boolean has(int[] a,int f) {return Arrays.binarySearch(a,f)>=0;}
    static int[] minus(int[] a,int f) {
        int p=Arrays.binarySearch(a,f);
        need(p>=0,"missing principal formula");
        int[] r=new int[a.length-1];
        System.arraycopy(a,0,r,0,p);
        System.arraycopy(a,p+1,r,p,r.length-p);
        return r;
    }
    static final boolean sets=Boolean.getBoolean("sets");
    static class File {
        Tape ids=new Tape();
        ArrayList<int[]> proof=new ArrayList<>();
        long lines,steps,induction,keeps;
        int[] q=new int[8];
        int n;
        String parse(String s) {
            n=0;
            int k=s.indexOf(' ');
            if(k<0)return s;
            String name=s.substring(0,k);
            while(k<s.length()) {
                int next=s.indexOf(' ',k+1);
                if(next<0)next=s.length();
                need(k+1<next && s.charAt(k+1)!='+',"integer required");
                int a=Integer.parseInt(s,k+1,next,10);
                need(-(1<<30)<a && a<(1<<30),"integer range");
                if(n==q.length)q=Arrays.copyOf(q,n*2);
                q[n++]=a;k=next;
            }
            return name;
        }
        void size(int count){need(n==count,"arity");}
        int id(int j) {
            int a=q[j];
            need(a!=0 && Math.abs(a)<ids.size,"syntax reference");
            int e=ids.get(Math.abs(a));
            if(a>0)return e;
            need(formula(e),"negative term reference");return -e;
        }
        int f(int j) {int a=id(j);need(formula(a),"formula required");return a;}
        int[] prior(int j) {
            need(q[j]>0&&q[j]<=proof.size(),"proof reference");
            return proof.get(q[j]-1);
        }
        int[] infer(String op) {
            switch(op) {
                case "id": {
                    size(1);int a=f(0);need(sets||atom(a),"atomic identity");return new int[]{a,-a};
                }
                case "refl": size(1);return new int[]{eq(id(0),id(0))};
                case "pa": size(4);return new int[]{arithmetic(q[0],id(1),id(2),id(3))};
                case "eq": {
                    size(4);int x=id(0),a=id(1),b=id(2),g=f(3);
                    need(var(x)&&term(a)&&term(b)&&atom(g),"equality substitution");
                    return new int[]{-eq(a,b),-sub(g,x,a),sub(g,x,b)};
                }
                case "ind": {
                    size(2);int x=id(0),g=f(1);
                    need(var(x)&&kind(g)>0,"induction must be bounded");
                    ++induction;
                    int step=all(x,imp(g,sub(g,x,add(x,U))));
                    return new int[]{imp(sub(g,x,Z),imp(step,all(x,g)))};
                }
                case "w": case "c": {
                    need(!sets,"unknown inference");size(2);
                    if(op.equals("w"))return with(prior(0),f(1));
                    int[] rest=minus(prior(0),f(1));
                    need(has(rest,f(1)),"contraction multiplicity");return rest;
                }
                case "cut": {
                    size(3);int a=f(2);
                    return join(minus(prior(0),a),minus(prior(1),-a));
                }
                case "and": {
                    size(4);int a=f(2),b=f(3);
                    int[] l=minus(prior(0),a),r=minus(prior(1),b);
                    need(sets||Arrays.equals(l,r),"conjunction context");
                    return with(sets?join(l,r):l,and(a,b));
                }
                case "or": {
                    size(3);int a=f(1),b=f(2);
                    int[] l=prior(0);
                    if(sets)need(has(l,a)||has(l,b),"missing disjunct");
                    if(!sets||has(l,a))l=minus(l,a);
                    if(!sets||has(l,b))l=minus(l,b);
                    return with(l,or(a,b));
                }
                case "all": case "ex": {
                    size(4);int x=id(1),g=f(2),t=id(3);
                    need(var(x)&&term(t),"quantifier terms");
                    int[] rest=minus(prior(0),sub(g,x,t));
                    if(op.equals("ex"))return with(rest,make('E',x,g));
                    int[] result=with(rest,all(x,g));
                    need(var(t),"eigenvariable");
                    for(int v:result)need(!occurs(t,v),"free eigenvariable");
                    return result;
                }
                default:throw new IllegalArgumentException("unknown inference");
            }
        }
        int read(String path,int goal) throws IOException {
            try(BufferedReader in=new BufferedReader(new FileReader(path,java.nio.charset.StandardCharsets.US_ASCII),1<<17)) {
                String s;
                int answer=0;
                while((s=in.readLine())!=null) {
                    ++lines;need(answer==0,"trailing line");
                    String op=parse(s);
                    if(op.equals("0")||op.equals("1")) {
                        size(0);ids.add(op.equals("0")?Z:U);
                    } else if(op.equals("v")) {
                        size(1);ids.add(make('v',q[0],0));
                    } else if(op.length()==1 && "+*R<=|E".indexOf(op.charAt(0))>=0) {
                        size(2);ids.add(make(op.charAt(0),id(0),id(1)));
                    } else if(goal==0) {
                        need(op.equals("goal"),"target expected");size(1);answer=f(0);
                        need(free.get(Math.abs(answer))==0,"open goal");
                    } else if(op.equals("end")) {
                        size(1);int[] p=prior(0);
                        need(p.length==1 && p[0]==goal,"wrong conclusion");answer=goal;
                    } else if(op.equals("keep")) {
                        ArrayList<int[]> kept=new ArrayList<>(n);
                        for(int j=0;j<n;j++)kept.add(prior(j));
                        proof=kept;++keeps;
                    } else {
                        int[] out=infer(op);
                        Arrays.sort(out);
                        if(sets) {
                            int count=0;
                            for(int x:out)if(count==0||out[count-1]!=x)out[count++]=x;
                            if(count!=out.length)out=Arrays.copyOf(out,count);
                        }
                        proof.add(out);
                        if(++steps%10000000==0)System.err.println(steps+" inferences");
                    }
                }
                need(answer!=0,"incomplete file");
                return answer;
            }
        }
    }
    public static void main(String[] args) {
        File statement=new File(), stream=new File();
        try {
            need(args.length==2,"expected goal path and proof path");
            int goal=statement.read(args[0],0);
            stream.read(args[1],goal);
            System.out.printf("OK %s %,d inferences, %,d bounded inductions, %,d declarations, %,d keep lists%n",
                    sets?"SET":"LK",stream.steps,stream.induction,stream.ids.size-1,stream.keeps);
        } catch(Exception e) {
            System.err.println("REJECT "+(stream.lines>0?"line "+stream.lines:"goal line "+statement.lines)+" "+e);
            System.exit(1);
        }
    }
}

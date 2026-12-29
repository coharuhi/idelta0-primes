#define PY_SSIZE_T_CLEAN
#include <Python.h>
#include "compact.hpp"
#include <charconv>
#include <unordered_map>
#include <cstdlib>
#include <cstdio>
using namespace compact;
namespace {
FILE *file=nullptr;
struct Item{
    int a,b;
    U vars;
    char op;
    U hash()const{return hash64(fields(a,b) ^ (Wide(op)*0x9e3779b97f4a7c15ULL));}
    bool operator==(const Item&t)const{return a==t.a&&b==t.b&&op==t.op;}
};
Pool<Item> table;
Supports sets;
std::unordered_map<int,Item> old;
int off;
Item get(int i){
    i=std::abs(i);
    if(i<=off)return old.at(i);
    if(U(i-off)>=table.all.size)throw std::runtime_error("undeclared syntax");
    return table.all[i-off];
}
void number(int i){
    char b[16];auto p=std::to_chars(b,b+16,i).ptr;
    fputc(' ',file);fwrite(b,1,p-b,file);
}
int make(char op,int a,int b){
    Item d{a,b,0,op};
    auto h=table.find(d);
    if(h)return off+h;
    if(op=='v')d.vars=sets.bit(a);
    else if(op=='E')d.vars=sets.combine(get(b).vars,get(a).vars,11,true);
    else if(op!='0'&&op!='1')d.vars=sets.combine(get(a).vars,get(b).vars);
    U id=table.insert(d);
    fputc(op,file);
    if(op!='0'&&op!='1'){number(a);if(op!='v')number(b);}
    fputc('\n',file);
    return off+id;
}
struct Record{int n=0,v=0,t=0,r=0;};
std::vector<Record> cache(1u<<20);
int replace(int n,int v,int t,int i,U mask){
    if(n==v)return t;
    if(t==v)return n;
    if(n<0)return -replace(-n,v,t,i,mask);
    auto e=get(n);
    if(!sets.has(e.vars,i))return n;
    auto&h=cache[hash64(fields(n,t)^uint64_t(v)*0x9e3779b97f4a7c15ULL)&(cache.size()-1)];
    if(h.n==n&&h.v==v&&h.t==t)return h.r;
    if(e.op=='?')throw std::runtime_error("unexpected replacement inside retained formula");
    int a=e.a;
    if(e.op=='E'){
        if(sets.has(mask,get(a).a))throw std::runtime_error("variable capture in substitution");
    }else a=replace(a,v,t,i,mask);
    int b=replace(e.b,v,t,i,mask);
    int r=make(e.op,a,b);h={n,v,t,r};
    return r;
}
#define BEGIN try{
#define END }catch(std::exception&e){PyErr_SetString(PyExc_ValueError,e.what());return nullptr;}
PyObject* start(PyObject*,PyObject*args){
    const char*path;
    if(!PyArg_ParseTuple(args,"si",&path,&off))return nullptr;
    if(file||table.all.size>1){PyErr_SetString(PyExc_ValueError,"one proof per process");return nullptr;}
    file=fopen(path,"w");if(!file)return PyErr_SetFromErrno(PyExc_OSError);
    setvbuf(file,nullptr,_IOFBF,1024*1024);Py_RETURN_NONE;
}
PyObject* shut(PyObject*,PyObject*){
    bool bad=ferror(file);int rc=fclose(file);file=nullptr;
    if(bad||rc)return PyErr_SetFromErrno(PyExc_OSError);
    Py_RETURN_NONE;
}
PyObject* raw(PyObject*,PyObject*u){
    auto s=PyUnicode_AsUTF8(u);if(!s)return nullptr;
    if(fputs(s,file)<0)return PyErr_SetFromErrno(PyExc_OSError);
    Py_RETURN_NONE;
}
PyObject* emit(PyObject*,PyObject*args){
    Py_ssize_t n=PyTuple_GET_SIZE(args);
    const char *s=PyUnicode_AsUTF8(PyTuple_GET_ITEM(args,0));if(!s)return nullptr;
    fputs(s,file);
    for(Py_ssize_t k=1;k<n;k++){
        long j=PyLong_AsLong(PyTuple_GET_ITEM(args,k));if(j==-1&&PyErr_Occurred())return nullptr;
        number(j);
    }
    fputc('\n',file);Py_RETURN_NONE;
}
PyObject* put(PyObject*,PyObject*args){BEGIN
    int a=0,b=0;const char*s;
    if(!PyArg_ParseTuple(args,"s|ii",&s,&a,&b))return nullptr;
    return PyLong_FromLong(make(*s,a,b));
END}
PyObject* count(PyObject*,PyObject*){return PyLong_FromLong(off+table.all.size);}
PyObject* entry(PyObject*,PyObject*x){BEGIN
    Item e=get(PyLong_AsLong(x));
    if(e.op=='?')return Py_BuildValue("(s)","retained");
    if(e.op=='v')return Py_BuildValue("(Ci)",int(e.op),e.a);
    if(e.op=='0'||e.op=='1')return Py_BuildValue("(C)",int(e.op));
    return Py_BuildValue("(Cii)",int(e.op),e.a,e.b);
END}
PyObject* support(PyObject*,PyObject*x){BEGIN
    U result[128]={};
    sets.dump(get(PyLong_AsLong(x)).vars,result);
    return PyBytes_FromStringAndSize((const char*)result,sizeof result);
END}
PyObject* retain(PyObject*,PyObject*args){BEGIN
    int n;const char*s;Py_ssize_t len;
    if(!PyArg_ParseTuple(args,"iy#",&n,&s,&len))return nullptr;
    U data[128];if(len!=sizeof data)throw std::runtime_error("incorrect mask length");
    memcpy(data,s,len);
    old[n]={0,0,sets.load(data),'?'};Py_RETURN_NONE;
END}
PyObject* sub(PyObject*,PyObject*args){BEGIN
    int f,v,t;if(!PyArg_ParseTuple(args,"iii",&f,&v,&t))return nullptr;
    auto x=get(v);if(x.op!='v')throw std::runtime_error("not a variable");
    return PyLong_FromLong(replace(f,v,t,x.a,get(t).vars));
END}
PyMethodDef methods[]={
    {"start",start,METH_VARARGS,nullptr},{"shut",shut,METH_NOARGS,nullptr},
    {"raw",raw,METH_O,nullptr},{"emit",emit,METH_VARARGS,nullptr},
    {"put",put,METH_VARARGS,nullptr},{"count",count,METH_NOARGS,nullptr},
    {"entry",entry,METH_O,nullptr},{"support",support,METH_O,nullptr},
    {"retain",retain,METH_VARARGS,nullptr},{"sub",sub,METH_VARARGS,nullptr},
    {nullptr,nullptr,0,nullptr}};
PyModuleDef mod={PyModuleDef_HEAD_INIT,"_writer",nullptr,-1,methods};
}
PyMODINIT_FUNC PyInit__writer(void){return PyModule_Create(&mod);}

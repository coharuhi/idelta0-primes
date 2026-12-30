"""Derive the reading and regular-label requirements from product laws."""
from product_labels import ProductRows,ProductLabels
from fibers import Products,Fibers
from dyadic import Powers
from short import *


class Projected:
    register_type=ProductRows

    def prepare_assignment(self,s):
        C=self.C
        k,B,field=self.field_args=vs(8120,3)
        p,q,r=sq(sq(C.H)),sq(self.K),V(7470)
        self.field_top=hyp(s.b.place(k,B))
        self.field_size=hyp(EQ(mul(q,B),p))
        cls=getattr(self,"products_type",Products)
        f=self.products=cls(s,p,q,r,B,k,field,hyp(s.b.place(r,q)),self.field_top)
        self.register.shear=Fibers(C,self.cells.N,self.args0[2],self.cells.palette,f)
        return super().prepare_assignment(s)

    def __init__(self,C):
        super().__init__(C)
        self.labels=ProductLabels(self.register,self.N)
        self.rows0.labels=self.labels
        self.labels.prepare()

    def regular_space(self,i,j):return (i,j)
    def regular_tag(self,i,j,s):return self.labels.fresh(i,j,s)

    def all_args(self):return [*super().all_args(),*self.field_args]

    def guards(self):
        return [*super().guards(),self.field_top,self.field_size,self.labels.factor]

    def criteria(self):
        return [*given([self.products.defined(),self.products.cancel()]),*super().criteria()]

    def sample_data(self,word,data):return AND(word,data)

    def conditions_at(self,j):return [self.pre_kept(j),self.post_kept(j)]

    def read_data(self,body):
        word,data=split(body)
        return word,self.readable,data

    def further_laws(self,fn,branch_laws):
        G=self.register.shear
        G.prepare()
        self.readable=G.frequency(self.coloring()[0])
        rule=G.theorem(self.C.factors,self.cells.select,self.bits)
        proof=self.labels.theorem(rule,branch_laws,fn)
        self.regular_pairs=check(self.requirements()[3].f,proof)
        stats('projected readings and high-bit regular labels from the two field laws')

    def extract_conditions(self,j,facts,final,power):
        width=self.args0[2]
        n=mul(j,self.last_digit.r)
        dyadic=law(Powers(self.sample.b).least(),n,width,power)
        return [*split(facts),cut(dyadic,self.regular_pairs)]

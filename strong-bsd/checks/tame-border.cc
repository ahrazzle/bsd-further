// Mixed coefficients in the two tame directions, including local p-torsion.
#define main prime_selmer_driver
#include "prime-selmer.cc"
#undef main

namespace {
struct Direction {
    int q, g, trace_q;
    std::vector<int> labels;
    Direction(int p,int l) : q(l), g(generator(q)), trace_q(trace(q)), labels(q,-1) {
        int a = 1;
        for (int i=0;i<q-1;++i) {
            require(labels[a]==-1,"repeated unit");
            labels[a]=i%p;
            a=int64_t(a)*g%q;
        }
        require(a==1 && !labels[q-1],"even character");
    }
};
void compare(int p,int q,int r,const Periods& form) {
    require(prime(p) && p<=103 && prime(q) && prime(r) && q!=r,"primes");
    require((q-1)%p==0 && (r-1)%p==0 && N%q && N%r,"allowed");
    require(int64_t(q)*r<=500000000,"conductor limit");
    Direction A(p,q), B(p,r);
    const int m=q*r;
    std::vector<std::vector<int64_t>> coeff(p,std::vector<int64_t>(p));
    for (int a=1;a<=m/2;++a) {
        int x=A.labels[a%q], y=B.labels[a%r];
        if (x>=0 && y>=0) coeff[x][y]+=2*form.integral(a,m);
    }
    int64_t mass=0,s=0,t=0,u=0,v=0,w=0;
    for (int i=0;i<p;++i) for (int j=0;j<p;++j) {
        int64_t c=coeff[i][j];
        mass+=c;
        c%=p;
        s+=c*i;t+=c*j;
        u+=c*i*(i-1)/2;v+=c*i*j;w+=c*j*(j-1)/2;
    }
    require(mass==0 && s%p==0 && t%p==0,"low coefficients");
    auto res=[&](int64_t x){return (x%p+p)%p;};
    std::cout<<p<<" "<<q<<" "<<A.g<<" "<<A.trace_q<<" "<<r<<" "<<B.g<<" "<<B.trace_q
             <<" "<<res(u)<<" "<<res(v)<<" "<<res(w)<<std::endl;
}
}
int main(int argc,char** argv) try {
    require(argc>1 && argc%3==1,"triples p q r");
    Periods form;
    for (int i=1;i<argc;i+=3) compare(number(argv[i]),number(argv[i+1]),number(argv[i+2]),form);
    return 0;
} catch (const std::exception& e) {
    std::cerr<<e.what()<<'\n';
    return 1;
}

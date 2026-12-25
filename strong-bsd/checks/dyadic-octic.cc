// Primitive ring character mean for E of conductor 389 over Q(i).
// Share only the Legendre sum, ball wrapper and helper data with the
// quartic calculation. Use C++20 and FLINT 3 with GMP and MPFR.
#define main dyadic_quartic_main
#include "dyadic-quartic.cc"
#undef main

namespace {
void primitive_mean(int level,int limit,int lower,int upper) {
    const int step=1<<(level-1);
    std::vector<int> prime(limit+1),theta(limit+1);
    for(int x=1;x*x<=limit;x+=2) {
        ++theta[x*x];
        for(int y=step;x*x+y*y<=limit;y+=step)
            theta[x*x+y*y]+=(y/step)%2?-2:2;
    }
    std::vector<int64_t> a(limit+1),c(limit+1);
    int traces=0;
    a[1]=1;
    for(int n=3;n<=limit;n+=2) {
        if(!prime[n]) {
            // A zero mean at a prime does not imply a zero mean at all
            // multiples. Check the full support before skipping a trace.
            bool need=n==N || n<=limit/n;
            for(int m=n;!need && m<=limit;m+=2*n)
                need=theta[m]!=0;
            if(need) { a[n]=trace(n);++traces; }
            for(int k=n;k<=limit;k+=2*n) if(!prime[k]) prime[k]=n;
        } else {
            int p=prime[n],k=n/p;
            a[n]=a[k]*a[p];
            if(k%p==0 && p!=N) a[n]-=p*a[k/p];
        }
    }
    require(a[3]==-2 && a[N]==1 && theta[1]==1,"initial data");
    for(int d=1;d*d<=limit;d+=2) if(d%N) {
        int sign=d%4==1?d:-d;
        for(int m=1;m<=limit/(d*d);m+=2)
            c[d*d*m]+=sign*a[m]*theta[m];
    }
    Ball z,k,nu,scale,total,lo,hi;
    arb_const_pi(scale.v,prec);
    arb_div_ui(scale.v,scale.v,step,prec);
    arb_sqrt_ui(z.v,N,prec);
    arb_div(scale.v,scale.v,z.v,prec);
    int nonzero=0;
    for(int n=1;n<=limit;++n) if(c[n]) {
        require(n%8==1,"support");
        ++nonzero;
        arb_sqrt_ui(z.v,n,prec);
        arb_mul(z.v,z.v,scale.v,prec);
        arb_hypgeom_bessel_k(k.v,nu.v,z.v,prec);
        arb_mul_si(k.v,k.v,4*c[n],prec);
        arb_div_ui(k.v,k.v,n,prec);
        arb_add(total.v,total.v,k.v,prec);
    }
    std::cout<<traces<<" prime traces, "<<nonzero
             <<" nonzero terms, partial average derivative ";
    arb_printn(total.v,20,0);
    std::cout<<'\n';
    arb_set_ui(lo.v,lower);arb_set_ui(hi.v,upper);
    require(arb_lt(lo.v,total.v) && arb_lt(total.v,hi.v),"partial sum");
}
}
#ifndef DYADIC_OCTIC_LIBRARY
int main() try {
    primitive_mean(4,1<<17,15,16);
    flint_cleanup();
    return 0;
} catch(const std::exception& e) {
    std::cerr<<e.what()<<'\n';
    return 1;
}
#endif

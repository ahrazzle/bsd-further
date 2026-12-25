// Derivative at one for the primitive order-four character over Q(i).
// See dyadic-quartic.md. Compile with FLINT 3 (Arb) and a C++20 compiler.
#include <flint/arb.h>
#include <flint/arb_hypgeom.h>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>

namespace {
constexpr int N=389, M=1<<18, prec=132;
void require(bool b, const char* msg) {
    if(!b) throw std::runtime_error(msg);
}
struct Ball {
    arb_t v;
    Ball() { arb_init(v); }
    ~Ball() { arb_clear(v); }
    Ball(const Ball&)=delete;
    Ball& operator=(const Ball&)=delete;
};

int trace(int p) {
    // Legendre sum for 4 x^3 + 4 x^2 - 8 x + 1.
    std::vector<int8_t> s(p,-1);
    s[0]=0;
    for(int j=1;j<=p/2;++j) s[int64_t(j)*j%p]=1;
    int f=1, b=0, c=32%p, e=24%p, a=0;
    for(int j=0;j<p;++j) {
        a-=s[f];
        f+=b; if(f>=p) f-=p;
        b+=c; if(b>=p) b-=p;
        c+=e; if(c>=p) c-=p;
    }
    require(int64_t(a)*a<=4*p,"Hasse");
    return a;
}

std::vector<int64_t> coefficients() {
    std::vector<int> p(M+1), theta(M+1);
    for(int x=1;x*x<=M;x+=2) {
        theta[x*x]++;
        for(int y=4;x*x+y*y<=M;y+=4)
            theta[x*x+y*y]+=y%8?-2:2;
    }
    std::vector<int64_t> a(M+1), c(M+1);
    a[1]=1;
    int traces=0;
    for(int n=3;n<=M;n+=2) {
        if(!p[n]) {
            // If n^2>M and theta[n]=0, no contributing index is a multiple of n.
            if(n<=M/n || theta[n]) { a[n]=trace(n); ++traces; }
            for(int k=n;k<=M;k+=2*n) if(!p[k]) p[k]=n;
        } else {
            int q=p[n], k=n/q;
            a[n]=a[k]*a[q];
            if(k%q==0 && q!=N) a[n]-=q*a[k/q];
        }
    }
    require(a[3]==-2 && a[N]==1 && theta[1]==1 && theta[17]==-2,"initial data");
    for(int d=1;d*d<=M;d+=2) if(d%N) {
        int sign=d%4==1?d:-d;
        for(int m=1;m<=M/(d*d);m+=2)
            c[d*d*m]+=sign*a[m]*theta[m];
    }
    for(int n=1;n<=M;++n) if(c[n]) require(n%8==1,"support");
    std::cout<<traces<<" prime traces\n";
    return c;
}
void evaluate() {
    auto c=coefficients();
    Ball z,k,nu,scale,total,lo,hi;
    arb_const_pi(scale.v,prec);
    arb_div_ui(scale.v,scale.v,4,prec);
    arb_sqrt_ui(z.v,N,prec);
    arb_div(scale.v,scale.v,z.v,prec);
    int nonzero=0;
    for(int n=1;n<=M;n+=8) if(c[n]) {
        ++nonzero;
        arb_sqrt_ui(z.v,n,prec);
        arb_mul(z.v,z.v,scale.v,prec);
        arb_hypgeom_bessel_k(k.v,nu.v,z.v,prec);
        arb_mul_si(k.v,k.v,4*c[n],prec);
        arb_div_ui(k.v,k.v,n,prec);
        arb_add(total.v,total.v,k.v,prec);
    }
    std::cout<<nonzero<<" nonzero terms, partial derivative ";
    arb_printn(total.v,20,0);
    std::cout<<'\n';
    arb_set_ui(lo.v,19);arb_set_ui(hi.v,20);
    require(arb_lt(lo.v,total.v) && arb_lt(total.v,hi.v),"partial sum");
}
}
int main() try {
    evaluate();
    flint_cleanup();
    return 0;
} catch(const std::exception& e) {
    std::cerr<<e.what()<<'\n';
    return 1;
}

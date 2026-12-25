// Certify one complex abscissa of the conductor-128 CM orbit.
// Compile as C++20 with FLINT 3, MPFR and GMP.
#include <flint/acb.h>
#include <flint/acb_poly.h>
#include <flint/acb_elliptic.h>
#include <array>
#include <iostream>
#include <stdexcept>
#include <vector>

namespace {
constexpr int prec = 1450, limit = 32768;
void require(bool b,const char *m) {
    if(!b) throw std::runtime_error(m);
}
struct Real {
    arb_t t;
    Real() { arb_init(t); }
    ~Real() { arb_clear(t); }
    Real(const Real&)=delete;
    Real& operator=(const Real&)=delete;
};
struct Complex {
    acb_t t;
    Complex() { acb_init(t); }
    ~Complex() { acb_clear(t); }
    Complex(const Complex&)=delete;
    Complex& operator=(const Complex&)=delete;
};

int trace_odd(int p) {
    std::vector<int> leg(p,-1);
    leg[0]=0;
    for(int j=1;2*j<p;++j) leg[j*j%p]=1;
    int a=0;
    for(int j=0;j<p;++j) {
        long long f=(4LL*j+4)*j%p;
        f=((f-8+p*3)*j+1)%p;
        a-=leg[f];
    }
    require(a*a<=4*p,"Hasse bound");
    return a;
}

void fourier(acb_poly_t f) {
    std::vector<int> first(limit+1),a(limit+1);
    a[1]=1;
    int count=0;
    for(int n=2;n<=limit;n++) {
        if(!first[n]) {
            ++count;
            for(int k=n;k<=limit;k+=n)
                if(!first[k]) first[k]=n;
            a[n]=(n==2?-2:trace_odd(n));
        } else {
            int p=first[n], k=n/p;
            a[n]=a[p]*a[k];
            if(k%p==0 && p!=389) a[n]-=p*a[k/p];
        }
        require(-2*n<=a[n] && a[n]<=2*n,"coefficient");
    }
    require(a[3]==-2 && a[389]==1,"coefficient signs");
    std::cout<<count<<" prime coefficients through "<<limit<<"\n";
    Complex v;
    for(int n=1;n<=limit;n++) {
        acb_set_si(v.t,a[n]);
        acb_div_ui(v.t,v.t,n,prec);
        acb_poly_set_coeff_acb(f,n,v.t);
    }
}

void logarithm(acb_t z) {
    // The four arguments are certified by the Python companion.
    acb_poly_t f;
    acb_poly_init(f);
    fourier(f);
    acb_zero(z);
    for(const auto& row : std::array<std::array<int,5>,4>{{
            {105,16,1556,1,1}, {673,16,1556,0,-1},
            {10441,128,11281,1,-1}, {673,16,3112,0,-1}}}) {
        auto [x,y,d,bar,s] = row;
        require(389*y>=2*d,"imaginary part");
        Complex q,v;
        arb_set_si(acb_realref(q.t),2*x);
        arb_set_si(acb_imagref(q.t),2*y);
        acb_div_ui(q.t,q.t,d,prec);
        acb_exp_pi_i(q.t,q.t,prec);
        acb_poly_evaluate_rectangular(v.t,f,q.t,prec);
        Real tail;
        arb_one(tail.t);
        arb_mul_2exp_si(tail.t,tail.t,-1400);
        acb_add_error_arb(v.t,tail.t);
        if(bar) acb_conj(v.t,v.t);
        acb_addmul_si(z,v.t,s,prec);
    }
    acb_poly_clear(f);
}

void abscissa(acb_t x) {
    // e[0], e[2], e[1] are the decreasing roots after shifting x by 1/3.
    Real pi,s,a,b,c,e[3],h,l,r;
    arb_const_pi(pi.t,prec);
    arb_sqrt_ui(s.t,7,prec);
    arb_set_si(a.t,-107);
    arb_div_ui(a.t,a.t,56,prec);
    arb_div(a.t,a.t,s.t,prec);
    arb_acos(a.t,a.t,prec);
    for(int k=0;k<3;k++) {
        arb_mul_ui(b.t,pi.t,2*k,prec);
        arb_add(b.t,b.t,a.t,prec);
        arb_div_ui(b.t,b.t,3,prec);
        arb_cos(b.t,b.t,prec);
        arb_mul(b.t,b.t,s.t,prec);
        arb_mul_ui(b.t,b.t,2,prec);
        arb_div_ui(e[k].t,b.t,3,prec);
    }
    require(arb_gt(e[0].t,e[2].t) && arb_gt(e[2].t,e[1].t),"root order");
    arb_sub(h.t,e[0].t,e[1].t,prec);
    arb_sqrt(h.t,h.t,prec);
    arb_sub(b.t,e[0].t,e[2].t,prec);
    arb_sqrt(b.t,b.t,prec);
    arb_agm(l.t,b.t,h.t,prec);
    arb_div(l.t,pi.t,l.t,prec);
    arb_sub(c.t,e[2].t,e[1].t,prec);
    arb_sqrt(c.t,c.t,prec);
    arb_agm(r.t,c.t,h.t,prec);
    arb_div(r.t,pi.t,r.t,prec);
    Complex z,tau;
    logarithm(z.t);
    acb_div_arb(z.t,z.t,l.t,prec);
    arb_div(acb_imagref(tau.t),r.t,l.t,prec);
    acb_elliptic_p(x,z.t,tau.t,prec);
    arb_mul(b.t,l.t,l.t,prec);
    acb_div_arb(x,x,b.t,prec);
    arb_one(b.t);
    arb_div_ui(b.t,b.t,3,prec);
    arb_sub(acb_realref(x),acb_realref(x),b.t,prec);
    require(acb_is_finite(x),"finite abscissa");
}

void verify() {
    const int u[32]={-86,99,69,181,38,42,85,18,82,53,134,-70,24,-45,10,-26,
                     -120,9,-92,-185,92,-65,-60,103,9,-24,109,65,-38,99,55,-90};
    const int b[32]={-156,108,-10,36,-22,-46,2,4,12,-150,-18,-146,-38,40,40,62,
                     -8,60,-74,84,266,-134,-36,114,-40,-166,-92,-72,-50,10,44,34};
    Complex x;
    abscissa(x.t);
    std::cout<<"CM x = ";
    acb_printn(x.t,28,0);
    std::cout<<"\n";
    Real root,eps;
    arb_set_ui(root.t,2);
    arb_root_ui(root.t,root.t,8,prec);
    arb_one(eps.t);
    arb_mul_2exp_si(eps.t,eps.t,-1100);
    int matches=0;
    for(int k=1;k<16;k+=2) {
        Complex a,z[8],w,v;
        acb_set_si(a.t,k);
        acb_mul_2exp_si(a.t,a.t,-3);
        acb_exp_pi_i(a.t,a.t,prec);
        acb_mul_arb(a.t,a.t,root.t,prec);
        acb_one(z[0].t);
        for(int j=1;j<8;j++) acb_mul(z[j].t,z[j-1].t,a.t,prec);
        acb_sub(w.t,z[7].t,z[5].t,prec);
        acb_add(w.t,w.t,a.t,prec);
        acb_sqrt(w.t,w.t,prec);
        for(int i=0;i<2;i++) {
            if(i) acb_neg(w.t,w.t);
            acb_add_ui(v.t,z[7].t,1,prec);
            acb_addmul_si(v.t,z[2].t,2,prec);
            acb_mul(v.t,v.t,w.t,prec);
            acb_sqrt(v.t,v.t,prec);
            for(int j=0;j<2;j++) {
                if(j) acb_neg(v.t,v.t);
                Complex p,q,e;
                for(int m=0;m<32;m++) {
                    require(-266<=u[m] && u[m]<=266 && -266<=b[m] && b[m]<=266,
                            "coordinate bound");
                    acb_set(e.t,z[m%8].t);
                    if(m&8) acb_mul(e.t,e.t,w.t,prec);
                    if(m&16) acb_mul(e.t,e.t,v.t,prec);
                    acb_addmul_si(p.t,e.t,u[m],prec);
                    acb_addmul_si(q.t,e.t,b[m],prec);
                }
                acb_div(p.t,p.t,q.t,prec);
                acb_sub(p.t,p.t,x.t,prec);
                require(acb_is_finite(p.t),"finite candidate");
                Real d;
                acb_abs(d.t,p.t,prec);
                if(arb_lt(d.t,eps.t)) {
                    std::cout<<"(k,i,j) = "<<k<<","<<i<<","<<j<<" gap ";
                    arb_printn(d.t,12,0);
                    std::cout<<"\n";
                    matches++;
                }
            }
        }
    }
    require(matches==1,"comparison at the selected precision");
}
}

int main() try {
    verify();
    flint_cleanup();
    return 0;
} catch(const std::exception& e) {
    std::cerr<<e.what()<<'\n';
    return 1;
}

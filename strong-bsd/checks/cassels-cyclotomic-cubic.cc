// Ball bounds for the conductor-nine derivative and cubic point height.
#define main verify_companion_level_two
#include "companion-three.cc"
#undef main
#include <flint/arb_hypgeom.h>

namespace {
constexpr int L=18000;
struct Ball {
    arb_t a;
    Ball(long n=0) { arb_init(a);arb_set_si(a,n); }
    Ball(const Ball& b) { arb_init(a);arb_set(a,b.a); }
    Ball& operator=(const Ball& b) { arb_set(a,b.a);return *this; }
    ~Ball() { arb_clear(a); }
    void show(const char* name) const {
        require(arb_is_finite(a),"ball");
        std::cout<<name<<" ";arb_printn(a,40,0);std::cout<<'\n';
    }
};
#define OP(sym,fun) Ball operator sym(const Ball& x,const Ball& y) { \
    Ball r;fun(r.a,x.a,y.a,precision);return r; }
OP(+,arb_add)
OP(-,arb_sub)
OP(*,arb_mul)
OP(/,arb_div)
#undef OP
Ball square(const Ball& x) { return x*x; }
Ball logarithm(const Ball& x) {
    Ball r;arb_log(r.a,x.a,precision);return r;
}
Ball root(const Ball& x) {
    Ball r;arb_sqrt(r.a,x.a,precision);return r;
}
Ball height(const Ball& pi) {
    Ball sum=logarithm(277163795208169L);
    for (int j:{1,2,4}) {
        Ball t;
        arb_cos(t.a,(2*j*pi/9).a,precision);
        t=2*t;
        Ball r=25*square(t)-58*t+31;
        Ball b=4*r*(r+30)*(r+51);
        Ball u=3*b/(square(square(r)-1530)+51*b);
        Ball scale=Ball(1)/2;
        for (int i=0;i<64;++i) {
            Ball k=1-119*square(u);
            require(arb_is_positive(k.a),"height denominator");
            sum=sum+scale*logarithm(k);
            scale=scale/4;
            u=4*u*(1-7*u)*(1-17*u)/square(k);
        }
    }
    arb_add_error_2exp_si(sum.a,-126);
    return sum/4;
}
std::vector<int> small_coefficients() {
    std::vector<int> a(L+1), spf(L+1);
    a[1]=1;
    for (int i=3;i<=L;i+=2) {
        if (!spf[i]) {
            a[i]=trace(i);
            for (int j=i;j<=L;j+=2*i) if (!spf[j]) spf[j]=i;
        } else {
            int p=spf[i];
            a[i]=a[p]*a[i/p];
            if (N%p && i/p%p==0) a[i]-=p*a[i/p/p];
        }
    }
    return a;
}
Ball derivative(const Ball& pi) {
    auto a=small_coefficients();
    Ball k=2*pi/(9*root(N)),one(1);
    acb_ptr v=_acb_vec_init(9);
    acb_t zeta,tau,w,tmp,sum;
    acb_init(zeta);acb_init(tau);acb_init(w);acb_init(tmp);acb_init(sum);
    acb_unit_root(zeta,9,precision);
    for (int j=0,b=1;j<3;++j,b=b*4%9) {
        acb_pow_ui(v+b,zeta,3*j,precision);
        acb_neg(v+9-b,v+b);
    }
    for (int b=1;b<9;++b) {
        acb_pow_ui(tmp,zeta,b,precision);
        acb_addmul(tau,v+b,tmp,precision);
    }
    acb_mul(w,tau,tau,precision);
    acb_mul(w,w,v+N%9,precision);
    acb_div_ui(w,w,9,precision);
    acb_neg(tmp,zeta);
    require(acb_overlaps(w,tmp),"sign");
    for (int n=1;n<=L;++n) if (a[n] && n%3) {
        Ball h;
        arb_hypgeom_expint(h.a,one.a,(k*n).a,precision);
        acb_addmul_arb(sum,v+n%9,(h*a[n]/n).a,precision);
    }
    acb_conj(tmp,sum);
    acb_submul(sum,w,tmp,precision);
    arb_add_error_2exp_si(acb_realref(sum),-121);
    arb_add_error_2exp_si(acb_imagref(sum),-121);
    std::cout<<"Derivative ";acb_printn(sum,40,0);std::cout<<'\n';
    Ball value;
    acb_abs(value.a,sum,precision);
    _acb_vec_clear(v,9);
    acb_clear(zeta);acb_clear(tau);acb_clear(w);acb_clear(tmp);acb_clear(sum);
    return value;
}
}
int main() try {
    Ball pi,agm;
    arb_const_pi(pi.a,precision);
    arb_agm(agm.a,root(51).a,root(30).a,precision);
    Ball omega=2*pi/agm;
    Ball h=height(pi);
    h.show("Height");
    require(arb_lt(h.a,Ball(9).a),"index");
    Ball modulus=derivative(pi);
    Ball ratio=modulus/(omega*h);
    ratio.show("Normalized modulus");
    Ball diff=square(ratio)-1;
    diff.show("BSD quotient minus one");
    require(arb_contains_zero(diff.a) && arb_rel_accuracy_bits(ratio.a)>106,"comparison");
    flint_cleanup();
    return 0;
} catch (const std::exception& e) {
    std::cerr<<e.what()<<'\n';
    return 1;
}

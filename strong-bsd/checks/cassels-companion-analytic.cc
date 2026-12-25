// Real leading term of the reflected rank-two twist. See cassels-companion-analytic.md.
#include <gmpxx.h>
#include <flint/arb.h>
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <vector>

namespace {
constexpr int D=45363, limit=52000000, order=28;
constexpr slong prec=448;
constexpr ulong N=19040UL*D*D;
struct Ball {
    arb_t x;
    Ball() { arb_init(x); }
    ~Ball() { arb_clear(x); }
    Ball(const Ball&) = delete;
    Ball& operator=(const Ball&) = delete;
};
void check(bool value, const char *message) {
    if (!value) throw std::runtime_error(message);
}
void show(const char *label, const Ball& a) {
    check(arb_is_finite(a.x),label);
    std::cout << label << " ";
    arb_printn(a.x,38,0);
    std::cout << '\n';
}
void set_int(Ball& a, const mpz_class& z) {
    fmpz_t t;
    fmpz_init(t);
    fmpz_set_mpz(t,z.get_mpz_t());
    arb_set_fmpz(a.x,t);
    fmpz_clear(t);
}
std::vector<int> coefficients(const char *path) {
    std::ifstream data(path);
    std::vector<uint16_t> spf(limit/2);
    for (int p=3;p*p<=limit;p+=2) if (!spf[p/2])
        for (int j=p*p;j<limit;j+=2*p)
            if (!spf[j/2]) spf[j/2]=p;
    std::vector<int> sign(D,1);
    for (int p : {3,15121}) {
        std::vector<int> chi(p,-1);
        chi[0]=0;
        for (int i=1;i<p;++i) chi[i*i%p]=1;
        for (int m=0;m<D;++m) sign[m]*=chi[m%p];
    }
    std::vector<int> a(limit/2);
    a[0]=1;
    int count=0;
    for (int m=3;m<limit;m+=2) {
        int p=spf[m/2];
        if (!p) {
            long ap;
            check(bool(data>>p>>ap) && p==m && ap>=-15000 && ap<=15000 && ap*ap<=4*p,
                  "prime list or trace bound");
            a[m/2]=sign[m%D]*ap;
            ++count;
        } else {
            int v=m/p;
            long t=long(a[p/2])*a[v/2];
            if (N%p && !(v%p)) t-=long(p)*a[(v/p)/2];
            check(std::abs(t)<=2*m,"coefficient bound");
            a[m/2]=t;
        }
    }
    data>>std::ws;
    check(data.eof(),"trailing data");
    std::cout << "odd prime traces " << count << std::endl;
    return a;
}
void folded(Ball& result, const std::vector<int>& coeff) {
    Ball pi,h,ga,p2,L;
    arb_const_pi(pi.x,prec);
    arb_const_euler(ga.x,prec);
    arb_sqr(p2.x,pi.x,prec);
    arb_div_ui(p2.x,p2.x,12,prec);
    arb_sqrt_ui(h.x,N,prec);
    arb_div(h.x,pi.x,h.x,prec);
    arb_mul_2exp_si(h.x,h.x,1);
    int blocks=0;
    for (int left=1;left<=limit;) {
        int radius=left/128, c=left+radius, end=std::min(limit,c+radius);
        c=std::min(c,end);
        std::array<mpz_class,order+1> moments;
        mpz_class power;
        for (int m=left+(left%2==0);m<=end;m+=2) {
            int a=coeff[m/2];
            if (!a) continue;
            power=a;
            moments[0]+=power;
            for (int j=1;j<=order;++j) {
                power*=m-c;
                moments[j]+=power;
            }
        }
        left=end+1;
        ++blocks;
        Ball x,E,H,J,t,q,temp,K,C,w,scale;
        arb_mul_ui(x.x,h.x,c,prec);
        arb_neg(q.x,x.x);
        arb_exp(E.x,q.x,prec);
        arb_log(H.x,x.x,prec);
        arb_add(H.x,H.x,ga.x,prec);
        arb_sqr(J.x,H.x,prec);
        arb_mul_2exp_si(J.x,J.x,-1);
        arb_add(J.x,J.x,p2.x,prec);
        arb_one(t.x);
        for (int j=1;j<=320;++j) {
            arb_mul(t.x,t.x,q.x,prec);
            arb_div_ui(t.x,t.x,j,prec);
            arb_div_ui(temp.x,t.x,j,prec);
            arb_add(H.x,H.x,temp.x,prec);
            arb_div_ui(temp.x,temp.x,j,prec);
            arb_add(J.x,J.x,temp.x,prec);
        }
        arb_add_error_2exp_si(H.x,-340);
        arb_add_error_2exp_si(J.x,-340);
        arb_one(scale.x);
        for (int j=0;j<=order;++j) {
            arb_div_ui(scale.x,scale.x,c,prec);
            set_int(w,moments[j]);
            arb_mul(w.x,w.x,scale.x,prec);
            arb_sub(K.x,J.x,K.x,prec);
            arb_sub(C.x,E.x,C.x,prec);
            arb_addmul(result.x,K.x,w.x,prec);
            arb_addmul(L.x,C.x,w.x,prec);
            // Apply (1+t)d/dt to the two consecutive primitives.
            arb_mul_ui(temp.x,J.x,j,prec);
            arb_sub(J.x,H.x,temp.x,prec);
            arb_div_ui(J.x,J.x,j+1,prec);
            arb_mul_ui(temp.x,H.x,j,prec);
            arb_sub(H.x,E.x,temp.x,prec);
            arb_div_ui(H.x,H.x,j+1,prec);
            arb_mul(E.x,E.x,q.x,prec);
            arb_div_ui(E.x,E.x,j+1,prec);
        }
    }
    std::cout << "blocks " << blocks << '\n';
    arb_mul_2exp_si(L.x,L.x,1);
    arb_mul_2exp_si(result.x,result.x,1);
    arb_add_error_2exp_si(L.x,-52);
    arb_add_error_2exp_si(result.x,-63);
    show("folded central check",L);
    check(arb_contains_zero(L.x),"central check");
    show("second derivative divided by two",result);
    check(arb_is_positive(result.x),"nonvanishing");
}
struct Point { mpq_class x,y; };
void point_check(const Point& p) {
    check(p.y*p.y==p.x*(p.x+10*D)*(p.x+17*D),"curve equation");
}
void height(Ball& out, const Point& p) {
    point_check(p);
    mpq_class x=p.x+17*D;
    mpq_class t=x*x-119L*D*D;
    mpq_class x2=t*t/(4*p.y*p.y);
    auto X=x2.get_num(), Z=x2.get_den();
    check(X>17*D*Z && Z%4==0,"first double");
    Ball num,u,f,a,b,tmp;
    set_int(num,X);
    arb_log(out.x,num.x,prec);
    set_int(u,D*Z);
    arb_div(u.x,u.x,num.x,prec);
    for (int j=0;j<64;++j) {
        arb_sqr(f.x,u.x,prec);
        arb_mul_si(f.x,f.x,-119,prec);
        arb_add_ui(f.x,f.x,1,prec);
        arb_log(tmp.x,f.x,prec);
        arb_mul_2exp_si(tmp.x,tmp.x,-1-2*j);
        arb_add(out.x,out.x,tmp.x,prec);
        arb_mul_si(a.x,u.x,-7,prec);
        arb_add_ui(a.x,a.x,1,prec);
        arb_mul_si(b.x,u.x,-17,prec);
        arb_add_ui(b.x,b.x,1,prec);
        arb_mul(a.x,a.x,b.x,prec);
        arb_mul(a.x,a.x,u.x,prec);
        arb_mul_2exp_si(a.x,a.x,2);
        arb_sqr(f.x,f.x,prec);
        arb_div(u.x,a.x,f.x,prec);
    }
    arb_add_error_2exp_si(out.x,-128);
    arb_mul_2exp_si(out.x,out.x,-2);
    show("height",out);
}
void regulator(Ball& r) {
    Point p{mpq_class("-694525123277807699491417470/962684290738440803569"),
            mpq_class("2927737064810653034288548175620735656600/29869353825875909826463462536503")};
    Point q{mpq_class("14139648000/49"),mpq_class("1684917065275200/343")};
    mpq_class slope=(p.y-q.y)/(p.x-q.x);
    mpq_class x=slope*slope-27*D-p.x-q.x;
    Point sum{x,slope*(p.x-x)-p.y};
    Ball a,b,c,t;
    height(a,p); height(b,q); height(c,sum);
    arb_sub(c.x,c.x,a.x,prec);
    arb_sub(c.x,c.x,b.x,prec);
    arb_mul_2exp_si(c.x,c.x,-1);
    arb_sqr(t.x,c.x,prec);
    arb_mul(r.x,a.x,b.x,prec);
    arb_sub(r.x,r.x,t.x,prec);
    show("regulator",r);
    arb_set_ui(t.x,1120);
    check(arb_is_positive(r.x)&&arb_lt(r.x,t.x),"regulator bound");
}
void period(Ball& omega) {
    Ball a,b,t;
    arb_sqrt_ui(a.x,17*D,prec);
    arb_sqrt_ui(b.x,10*D,prec);
    arb_agm(t.x,a.x,b.x,prec);
    arb_const_pi(omega.x,prec);
    arb_mul_2exp_si(omega.x,omega.x,1);
    arb_div(omega.x,omega.x,t.x,prec);
    show("full period",omega);
}
}
int main(int argc,char **argv) try {
    check(argc==2,"need prime coefficient file");
    Ball omega,r,lead;
    period(omega);
    regulator(r);
    folded(lead,coefficients(argv[1]));
    arb_div(lead.x,lead.x,omega.x,prec);
    arb_div(lead.x,lead.x,r.x,prec);
    arb_mul_2exp_si(lead.x,lead.x,-4);
    show("normalized leading term",lead);
    return 0;
} catch (const std::exception& e) {
    std::cerr << e.what() << '\n';
    return 1;
}

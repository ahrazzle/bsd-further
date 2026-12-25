// Fixed-point CM sums. Input consists of the oriented CM labels and ellan.
#include <flint/arb.h>
#include <flint/acb.h>
#include <flint/acb_elliptic.h>
#include <string>
#include <gmpxx.h>
#include <array>
#include <iostream>
#include <stdexcept>
#include <vector>

namespace {
constexpr long bits = 672;
constexpr long prec = bits+96;
constexpr int N = 19040;
constexpr int per = 2220;

struct Ball {
  arb_t x;
  Ball() { arb_init(x); }
  Ball(const Ball&) = delete;
  ~Ball() { arb_clear(x); }
};
mpz_class fixed(const Ball& a) {
  Ball y;
  arb_mul_2exp_si(y.x, a.x, bits);
  mpz_class z;
  fmpz_t h;
  fmpz_init(h);
  arf_get_fmpz(h,arb_midref(y.x),ARF_RND_NEAR);
  fmpz_get_mpz(z.get_mpz_t(),h);
  fmpz_clear(h);
  if (mag_cmp_2exp_si(arb_radref(y.x),-2)>=0)
    throw std::logic_error("insufficient input precision");
  return z;
}

using Z = mpz_class;
std::pair<Z,Z> value(long a,long b,const std::vector<int>& an) {
  Ball pi,decay,angle,z,mx,my;
  arb_const_pi(pi.x,prec);
  arb_sqrt_ui(decay.x,119,prec);
  arb_mul(decay.x,decay.x,pi.x,prec);
  arb_mul_ui(decay.x,decay.x,111,prec);
  arb_div_ui(decay.x,decay.x,a*N,prec);
  arb_mul_si(angle.x,pi.x,-b,prec);
  arb_div_ui(angle.x,angle.x,a*N,prec);
  arb_neg(decay.x,decay.x);
  arb_exp(z.x,decay.x,prec);
  arb_sin_cos(my.x,mx.x,angle.x,prec);
  arb_mul(mx.x,mx.x,z.x,prec);
  arb_mul(my.x,my.x,z.x,prec);
  Z re=fixed(mx),im=fixed(my),x=0,y=0,u,v,w;
  for (long i=per*a;i>=1;--i) {
    if (an[i]) {
      mpz_set_si(w.get_mpz_t(),an[i]);
      mpz_mul_2exp(w.get_mpz_t(),w.get_mpz_t(),bits);
      mpz_tdiv_q_ui(w.get_mpz_t(),w.get_mpz_t(),i);
      x+=w;
    }
    u=x*re; mpz_submul(u.get_mpz_t(),y.get_mpz_t(),im.get_mpz_t());
    v=x*im; mpz_addmul(v.get_mpz_t(),y.get_mpz_t(),re.get_mpz_t());
    mpz_tdiv_q_2exp(x.get_mpz_t(),u.get_mpz_t(),bits);
    mpz_tdiv_q_2exp(y.get_mpz_t(),v.get_mpz_t(),bits);
  }
  return {x,y};
}

const char *ru = "128526216017711164237109435698043323593304446889165099629164971958978211141912413106884340110245351813604056275522032103069164496420160552941741872459762836770421242799668592762720";
const char *rv = "104701568137506523140455592397427436915386913277839958342451763115232670463181443346353599909000320016496574187184678231876752803592504166297653515336274572313653700598918167252223";
const char *rw = "312953909501912499344322199169006987400041257818284762938175829651166718144279257683552653111132054259936063336159149443242558250069833417493180234114265136714231717223096143874302";
constexpr long pp = 960;
struct Real {
  arb_t x;
  Real(long n=0) { arb_init(x); arb_set_si(x,n); }
  Real(const Real& b) { arb_init(x); arb_set(x,b.x); }
  Real& operator=(const Real& b) { arb_set(x,b.x); return *this; }
  ~Real() { arb_clear(x); }
  void print(const char* name) const {
    std::cout << name << " = " << std::flush;
    arb_printn(x,30,0);
    std::cout << "\n";
  }
};
struct Complex {
  acb_t x;
  Complex() { acb_init(x); }
  Complex(const Complex&) = delete;
  ~Complex() { acb_clear(x); }
};
Real integer(const std::string& n) {
  Real x;
  if (arb_set_str(x.x,n.c_str(),pp))
    throw std::logic_error("bad integer");
  return x;
}
Real operator+(const Real& x,const Real& y) {
  Real z; arb_add(z.x,x.x,y.x,pp); return z;
}
Real operator-(const Real& x,const Real& y) {
  Real z; arb_sub(z.x,x.x,y.x,pp); return z;
}
Real operator*(const Real& x,const Real& y) {
  Real z; arb_mul(z.x,x.x,y.x,pp); return z;
}
Real operator/(const Real& x,const Real& y) {
  Real z; arb_div(z.x,x.x,y.x,pp); return z;
}
Real root(const Real& x) {
  Real y; arb_sqrt(y.x,x.x,pp); return y;
}
Real magnitude(const Real& x) {
  Real y; arb_abs(y.x,x.x); return y;
}
void check_lt(const Real& x,const Real& y) {
  if (!arb_lt(x.x,y.x))
    throw std::logic_error("interval bound failed");
}

Real real_root() {
  mpz_class lo = 0, hi = 1, den = 1;
  for (int j=0;j<900;++j) {
    mpz_class mid = lo+hi;
    den *= 2; lo *= 2; hi *= 2;
    mpz_class value = 1, power = 1;
    for (int k : {-1,0,-1,3,-1}) {
      power *= den;
      value = value*mid+k*power;
    }
    if (value < 0) lo = mid;
    else hi = mid;
  }
  Real x = integer(lo.get_str());
  arb_mul_2exp_si(x.x,x.x,-900);
  arb_add_error_2exp_si(x.x,-900);
  return x;
}


Real coefficient() {
  std::string a;
  if (!(std::cin>>a)) throw std::logic_error("missing coefficient");
  return integer(a);
}

Real polynomial(const Real& t) {
  Real sum, power=1;
  for (int j=0;j<5;++j) {
    sum=sum+power*coefficient();
    power=power*t;
  }
  return sum/coefficient();
}

Real integral(const Real& x) {
  check_lt(999,x);
  Complex a,b,c,u;
  acb_set_arb(a.x,(x-999).x);
  acb_set_arb(b.x,(x+111).x);
  acb_set_arb(c.x,(x+888).x);
  acb_elliptic_rf(u.x,a.x,b.x,c.x,0,pp);
  if (!arb_contains_zero(acb_imagref(u.x)))
    throw std::logic_error("nonreal integral");
  Real z;
  arb_set(z.x,acb_realref(u.x));
  return z;
}

Real cm() {
  std::vector<int> a{0};
  long n;
  if (!(std::cin>>n) || n!=per*239)
    throw std::logic_error("coefficient count");
  for (int i=1;i<=n;++i) {
    int c;
    if (!(std::cin>>c) || c< -2*i || c>2*i)
      throw std::logic_error("bad coefficient");
    a.push_back(c);
  }
  Z sum;
  long count=0;
  for (int i=0;i<21;++i) {
    long k,b,s;
    if (!(std::cin>>k>>b>>s) || k<1 || k>239 || s*s>4)
      throw std::logic_error("bad label");
    sum+=s*value(k,b,a).second;
    count+=s<0 ? -s : s;
  }
  std::string extra;
  if (count!=38 || (std::cin>>extra)) throw std::logic_error("bad labels");
  Real z=integer(sum.get_str());
  arb_mul_2exp_si(z.x,z.x,-bits);
  arb_add_error_2exp_si(z.x,-615);
  return z;
}

void verify() {
  Real pi,agm;
  arb_const_pi(pi.x,pp);
  check_lt(Real(199)/1000,111*pi*root(119)/N);
  arb_agm(agm.x,root(17).x,root(10).x,pp);
  Real period=pi/(agm*root(111));
  check_lt(Real(8)/100,period);
  check_lt(period,Real(9)/100);
  Real t=real_root();
  Real qx=polynomial(t), qy=polynomial(t);
  Real cx=polynomial(t), cy=polynomial(t);
  check_lt(qy,0); check_lt(cy,0);
  Real u=integral(qx),v=integral(cx),w=integral(1639);
  Real scale=integer("1"+std::string(180,'0'));
  check_lt(magnitude(scale*u/period-integer(ru)),Real(1)/2);
  check_lt(magnitude(scale*v/period-integer(rv)),Real(1)/2);
  check_lt(magnitude(scale*w/period-integer(rw)),Real(1)/2);
  Real s=cm();
  check_lt(magnitude(s/root(111)+u+6*w-5*period)*scale,Real(1)/10000);
  period.print("Real period");
  u.print("Twice Q integral"); v.print("C integral"); w.print("R integral");
  s.print("Weighted imaginary CM sum");
}
}

int main() {
  try {
    verify();
    flint_cleanup();
  } catch(const std::exception& e) {
    std::cerr<<e.what()<<"\n";
    return 1;
  }
}

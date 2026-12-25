// Real and imaginary period certificate for discriminant -119.
// The companion Python script supplies the Fourier coefficients on stdin.
#include <flint/acb.h>
#include <flint/acb_elliptic.h>
#include <flint/arb.h>
#include <gmpxx.h>
#include <array>
#include <exception>
#include <iostream>
#include <stdexcept>
#include <string>

namespace {
constexpr long bits = 640;
constexpr int terms = 420000;
const char *ru = "2026625202830169244273910068329017740755871549655765877491193126031887270742250198479941472173183517983653229414561589765248807014585889";
const char *rv = "1577735309082366624173525459595474690032478257391684925048818209064285406965659842253594399580589611847298186219146520047268556311761112";
constexpr std::array<long, 5> bx = {-3578, 1618, 393, 1633, -2209};
constexpr std::array<long, 5> cx = {-6969, 4001, 480, 1464, -3313};

struct Ball {
  arb_t x;
  Ball(long n=0) { arb_init(x); arb_set_si(x,n); }
  Ball(const Ball& b) { arb_init(x); arb_set(x,b.x); }
  Ball& operator=(const Ball& b) { arb_set(x,b.x); return *this; }
  ~Ball() { arb_clear(x); }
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
Ball integer(const std::string& n) {
  Ball x;
  if (arb_set_str(x.x,n.c_str(),bits))
    throw std::logic_error("bad integer");
  return x;
}
Ball operator+(const Ball& x,const Ball& y) {
  Ball z; arb_add(z.x,x.x,y.x,bits); return z;
}
Ball operator-(const Ball& x,const Ball& y) {
  Ball z; arb_sub(z.x,x.x,y.x,bits); return z;
}
Ball operator*(const Ball& x,const Ball& y) {
  Ball z; arb_mul(z.x,x.x,y.x,bits); return z;
}
Ball operator/(const Ball& x,const Ball& y) {
  Ball z; arb_div(z.x,x.x,y.x,bits); return z;
}
Ball root(const Ball& x) {
  Ball y; arb_sqrt(y.x,x.x,bits); return y;
}
Ball magnitude(const Ball& x) {
  Ball y; arb_abs(y.x,x.x); return y;
}
void check_lt(const Ball& x,const Ball& y) {
  if (!arb_lt(x.x,y.x))
    throw std::logic_error("interval bound failed");
}

Ball real_root() {
  mpz_class lo = 0, hi = 1, den = 1;
  for (int j=0;j<600;++j) {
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
  Ball x = integer(lo.get_str());
  arb_mul_2exp_si(x.x,x.x,-600);
  arb_add_error_2exp_si(x.x,-600);
  return x;
}

Ball log_length(const Ball& t,const std::array<long,5>& a) {
  Ball x,y;
  for(int i=4;i>=0;--i) x=x*t+a[i];
  x=x/119;
  check_lt(x,-20);
  Complex z1,z2,z3,v;
  acb_set_arb(z1.x,(0-x).x);
  acb_set_arb(z2.x,(10-x).x);
  acb_set_arb(z3.x,(17-x).x);
  acb_elliptic_rf(v.x,z1.x,z2.x,z3.x,0,bits);
  if (!arb_contains_zero(acb_imagref(v.x)))
    throw std::logic_error("nonreal integral");
  arb_set(y.x,acb_realref(v.x));
  return y;
}

Ball cm_log(const Ball& pi) {
  Ball decay=pi*root(119)/38080;
  check_lt(Ball(899)/1000000,decay);
  Complex q,power;
  acb_set_arb_arb(q.x,(0-decay).x,(2499*pi/38080).x);
  acb_exp(q.x,q.x,bits);
  Ball sum,term;
  for (int i=1;i<=terms;++i) {
    long an;
    if (!(std::cin >> an) || an < -2L*i || an > 2L*i)
      throw std::logic_error("bad coefficient input");
    if (i%64==1) acb_pow_ui(power.x,q.x,i,bits);
    else acb_mul(power.x,power.x,q.x,bits);
    if (an) {
      arb_div_ui(term.x,acb_imagref(power.x),i,bits);
      arb_addmul_si(sum.x,term.x,an,bits);
    }
  }
  std::string extra;
  if (std::cin >> extra) throw std::logic_error("extra coefficients");
  arb_add_error_2exp_si(sum.x,-525);
  return sum;
}

void verify() {
  Ball pi,a,b;
  arb_const_pi(pi.x,bits);
  arb_agm(a.x,root(17).x,root(10).x,bits);
  arb_agm(b.x,root(17).x,root(7).x,bits);
  Ball w=pi/a, real=pi/b;
  for (const auto& v : {w,real}) {
    check_lt(Ball(4)/5,v);
    check_lt(v,1);
  }
  Ball t=real_root();
  Ball u=log_length(t,bx), v=log_length(t,cx);
  Ball scale=integer("1"+std::string(136,'0'));
  check_lt(magnitude(scale*u/w-integer(ru)),Ball(1)/2);
  check_lt(magnitude(scale*v/w-integer(rv)),Ball(1)/2);
  Ball cm=cm_log(pi);
  check_lt(magnitude(cm-2*u+w)*scale, Ball(1)/100000000);
  real.print("Real period"); w.print("Imaginary period length");
  u.print("B integral"); v.print("C integral"); cm.print("Imaginary CM integral");
}
}

int main() {
  try {
    verify();
    flint_cleanup();
  } catch (const std::exception& e) {
    std::cerr << e.what() << "\n";
    return 1;
  }
}

// Interval certificate for the conductor 11 anti-point.
// BSD_RADII_LIB uses only the shared Arb wrappers in descent-radii.cc.
#define BSD_RADII_LIB
#include "descent-radii.cc"
#include <flint/acb.h>
#include <flint/acb_elliptic.h>
#include <flint/arb_hypgeom.h>
#include <array>

namespace {
constexpr int bound = 360 * 85;
using Polynomial = array<const char *, 6>; // ascending numerator, denominator
const Polynomial xpoint = {
    "2528052667155921850746163667578915915",
    "518184442502420234523973012968262658",
    "-67540140836584123241399682084691398",
    "56757527219400731304876619872310963",
    "-658484089926587958325468490970448",
    "487215777385713490315674880344595735"};
const Polynomial xsum = {
    "-242292502853960865771045642339662196764395817100234455667854837090",
    "848351317511618001574162903952722350498567816735204002795677910356",
    "-445686446670339017931567547910957858476174168459660414444856980006",
    "107125656411572071459354990854740418853441088194053123156728913596",
    "-19490499974660930389218023686007649755924296275386229134872724991",
    "120069521480141731966822833215561010439281714091250885406103095105"};

Ball integer(const char *s) {
  Ball z;
  if (arb_set_str(z.x, s, precision))
    throw logic_error("bad integer");
  return z;
}

Ball real_root() {
  mpz_class lo = -5, hi = -4, den = 1;
  for (int j = 0; j < 300; ++j) {
    mpz_class mid = lo + hi;
    den *= 2;
    lo *= 2;
    hi *= 2;
    mpz_class value = 1, power = 1;
    for (int k : {-1, -4, 69, -195, 175}) {
      power *= den;
      value = value * mid + k * power;
    }
    if (value < 0)
      lo = mid;
    else
      hi = mid;
  }
  Ball z = integer(lo.get_str().c_str());
  arb_mul_2exp_si(z.x, z.x, -300);
  arb_add_error_2exp_si(z.x, -300);
  return z;
}

Ball eval(const Polynomial &a, const Ball &t) {
  Ball z;
  for (int i = 4; i >= 0; --i)
    z = z * t + integer(a[i]);
  return z / integer(a[5]);
}

struct Complex {
  acb_t x;
  Complex() { acb_init(x); }
  Complex(const Complex &) = delete;
  ~Complex() { acb_clear(x); }
};

Ball elliptic_integral(const Ball &x) {
  Complex a, b, c, value;
  Ball s = sqrt_ball(17);
  acb_set_arb(a.x, (3 - x).x);
  acb_set_arb(b.x, (-2 + s - x).x);
  acb_set_arb(c.x, (-2 - s - x).x);
  acb_elliptic_rf(value.x, a.x, b.x, c.x, 0, precision);
  if (!arb_contains_zero(acb_imagref(value.x)))
    throw logic_error("nonreal RF");
  Ball z;
  arb_set(z.x, acb_realref(value.x));
  return z;
}

vector<int> coefficients() {
  static_assert(sizeof(long) >= 8);
  vector<int> a(bound + 1), spf(bound + 1);
  a[1] = 1;
  for (int n = 2; n <= bound; ++n)
    if (!spf[n]) {
      for (int k = n; k <= bound; k += n)
        if (!spf[k])
          spf[k] = n;
      if (n == 2)
        continue;
      vector<int> cnt(n);
      for (long y = 0; y < n; ++y)
        ++cnt[y * y % n];
      int t = n;
      for (long x = 0; x < n; ++x)
        t -= cnt[((x*x*x + x*x - 25*x + 39) % n + n) % n];
      a[n] = t;
    } else {
      int p = spf[n], j = n / p;
      a[n] = a[p]*a[j] - ((j % p == 0 && 1088 % p) ? p*a[j/p] : 0);
    }
  if (a[2] || a[3] != -2 || a[5] != -4 || a[11] != -2 || a[17] != -1)
    throw logic_error("coefficient mismatch");
  return a;
}

Ball primitive(const vector<int> &a, const Ball &decay, const Ball &angle,
               int terms, bool imaginary, long error) {
  Complex q, power;
  acb_set_arb_arb(q.x, (-1 * decay).x, angle.x);
  acb_exp(q.x, q.x, precision);
  Ball sum, term;
  for (int n = 1; n <= terms; ++n)
    if (a[n]) {
      acb_pow_ui(power.x, q.x, n, precision);
      arb_div_ui(term.x, imaginary ? acb_imagref(power.x) : acb_realref(power.x),
                 n, precision);
      arb_addmul_si(sum.x, term.x, a[n], precision);
    }
  arb_add_error_2exp_si(sum.x, error);
  return sum;
}

void verify() {
  precision = 352;
  auto a = coefficients();
  Ball p = circle();
  Ball real = primitive(a, 2*p/1088, 14*p/1088, 6000, false, -38)
               - primitive(a, 2*p/1088, -622*p/1088, 6000, false, -38);
  check_lt(real, Ball(-17)/10);
  Ball s = sqrt_ball(17), agm;
  arb_agm(agm.x, sqrt_ball(5+s).x, sqrt_ball(5-s).x, precision);
  Ball period = p/agm;
  check_lt(period, 2);
  check_lt(1, period);
  real.print("real modular symbol");
  period.print("connected real period");

  // Seven primitive forms, each paired by conjugation and Fricke.
  Ball cm;
  for (auto [k,b] : array<pair<int,int>,7>{{
           {85,83247}, {40,9263}, {8,-8145}, {40,-25553},
           {43,22319}, {76,-69073}, {17,9263}}})
    cm = cm + 2*primitive(a, p*sqrt_ball(18271)/(1088*k), -b*p/(1088*k),
                          360*k, true, -180);

  Ball t = real_root(), x = eval(xpoint, t), xs = eval(xsum, t);
  check_lt(x, -17);
  check_lt(xs, -311);
  Ball u = elliptic_integral(x), v = elliptic_integral(xs);
  arb_agm(agm.x, sqrt_ball(5+s).x, sqrt_ball(2*s).x, precision);
  Ball w = p/agm;
  check_lt(1, w);
  check_lt(w, 2);
  Ball scale = integer("1000000000000000000000000000000000000");
  check_lt(magnitude(cm+u)*scale*scale, scale / 1000000000);
  check_lt(magnitude(scale*u/w - integer("231535497273061850945308965804118168")), Ball(1)/2);
  check_lt(magnitude(scale*v/w - integer("53111287232922787075539899453146268")), Ball(1)/2);
  cm.print("CM imaginary logarithm");
  u.print("first elliptic integral");
  v.print("second elliptic integral");
  w.print("imaginary period");

  precision = 128;
  Ball omega_a = 2*w/sqrt_ball(151);
  check_lt(Ball(173)/1000, omega_a);
  check_lt(omega_a, Ball(174)/1000);
  Ball beta = 2*p/sqrt_ball(24807488), sum, term, zero;
  check_lt(Ball(1)/800, beta);
  for (int m = 1; m <= 16000; ++m) {
    int chi = mpz_jacobi(mpz_class(m).get_mpz_t(), mpz_class(151).get_mpz_t());
    if (!a[m] || !chi)
      continue;
    arb_hypgeom_gamma_upper(term.x, zero.x, (beta*m).x, 0, precision);
    sum = sum + (2*chi*a[m])*term/m;
  }
  arb_add_error_2exp_si(sum.x, -20);
  check_lt(Ball(149)/10, sum);
  check_lt(sum, Ball(1491)/100);
  omega_a.print("quadratic twist period");
  sum.print("quadratic twist derivative");
}
} // namespace

#ifndef TAME_LOG_LIB
int main() {
  try {
    verify();
    flint_cleanup();
  } catch (const exception &e) {
    cerr << e.what() << endl;
    return 1;
  }
}
#endif

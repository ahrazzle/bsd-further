// Interval certificate for the unramified cubic trace.
#define TAME_LOG_LIB
#include "tame-log.cc"

namespace {
Ball cubic_root() {
  mpz_class lo = 1, hi = 2, den = 1;
  for (int j = 0; j < 200; ++j) {
    mpz_class mid = lo + hi;
    den *= 2;
    lo *= 2;
    hi *= 2;
    mpz_class value = mid*mid*mid + mid*den*den - 3*den*den*den;
    if (value < 0)
      lo = mid;
    else
      hi = mid;
  }
  Ball t = integer(lo.get_str().c_str());
  arb_mul_2exp_si(t.x, t.x, -200);
  arb_add_error_2exp_si(t.x, -200);
  return t;
}

void verify_cubic() {
  precision = 288;
  auto a = coefficients();
  Ball p = circle(), s = sqrt_ball(17), agm;
  arb_agm(agm.x, sqrt_ball(5+s).x, sqrt_ball(2*s).x, precision);
  Ball w = p/agm, t = cubic_root();
  Ball x = (-2441*t*t - 2978*t - 5526)/247;
  check_lt(x, -51);
  Ball u = elliptic_integral(x), cm;
  for (auto [k,b] : array<pair<int,int>,2>{{{2,-131}, {16,-8835}}})
    cm = cm + primitive(a, p*sqrt_ball(247)/(1088*k), -b*p/(1088*k),
                        1800*k, true, -104);
  Ball scale = integer("10000000000000000000000000");
  check_lt(magnitude(cm+u-w)*scale, Ball(1)/10000);
  check_lt(magnitude(u*scale/w - integer("1311391194025319132604809")), Ball(1)/2);
  cm.print("cubic CM imaginary logarithm");
  u.print("cubic elliptic integral");
  w.print("imaginary period");

  precision = 128;
  Ball omega = 2*w/sqrt_ball(247);
  check_lt(Ball(135)/1000, omega);
  check_lt(omega, Ball(136)/1000);
  Ball beta = 2*p/sqrt_ball(66377792), sum, term, zero;
  check_lt(Ball(1)/1300, beta);
  for (int m = 1; m <= 26000; ++m) {
    int chi = mpz_jacobi(mpz_class(m).get_mpz_t(), mpz_class(247).get_mpz_t());
    if (!a[m] || !chi)
      continue;
    arb_hypgeom_gamma_upper(term.x, zero.x, (beta*m).x, 0, precision);
    sum = sum + (2*chi*a[m])*term/m;
  }
  arb_add_error_2exp_si(sum.x, -20);
  check_lt(Ball(484)/10, sum);
  check_lt(sum, Ball(486)/10);
  omega.print("cubic twist period");
  sum.print("cubic twist derivative");
}
} // namespace

int main() {
  try {
    verify_cubic();
    flint_cleanup();
  } catch (const exception &e) {
    cerr << e.what() << endl;
    return 1;
  }
}

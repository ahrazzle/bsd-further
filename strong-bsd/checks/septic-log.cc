// Interval certificate for the conductor-one septic orbit.
#define TAME_LOG_LIB
#include "tame-log.cc"

namespace {
using SepticPolynomial = array<const char *, 8>;
const SepticPolynomial plain = {
    "-41424479", "48339887", "-91702014", "12911454", "-31327311",
    "29259115", "-25726421", "9362151"};
const SepticPolynomial first_pair = {
    "-12060124798477855", "7281136799872785", "-10721232296510250",
    "893662357027393", "-3419878721040841", "3362098511263207",
    "-2990910780314546", "213415607633373"};
const SepticPolynomial second_pair = {
    "-184700570144112189", "95145261843070165", "-158154377377429594",
    "16784166099720725", "-69871335192714849", "66602994203527664",
    "-52213069017048789", "84845339512999"};

Ball septic_root() {
  mpz_class lo = -1, hi = 0, den = 1;
  for (int j = 0; j < 288; ++j) {
    mpz_class mid = lo + hi;
    den *= 2;
    lo *= 2;
    hi *= 2;
    mpz_class value = 1, power = 1;
    for (int k : {-1, 1, 0, 3, -1, 3, 1}) {
      power *= den;
      value = value * mid + k * power;
    }
    if (value < 0)
      lo = mid;
    else
      hi = mid;
  }
  Ball t = integer(lo.get_str().c_str());
  arb_mul_2exp_si(t.x, t.x, -288);
  arb_add_error_2exp_si(t.x, -288);
  return t;
}

Ball septic_integral(const SepticPolynomial &a, const Ball &t) {
  Ball x;
  for (int j = 6; j >= 0; --j)
    x = x*t+integer(a[j]);
  x = x/integer(a[7]);
  check_lt(x, Ball(-67)/10);
  return elliptic_integral(x);
}

void verify_septic() {
  precision = 352;
  auto a = coefficients();
  Ball p = circle(), s = sqrt_ball(17), agm;
  arb_agm(agm.x, sqrt_ball(5+s).x, sqrt_ball(2*s).x, precision);
  Ball w = p/agm, t = septic_root();
  Ball cm = primitive(a, p*sqrt_ball(151)/5440, 1133*p/5440,
                      27000, true, -250);
  Ball scale = integer("1000000000000000000000000000000000000000000000000");
  Ball u = septic_integral(plain, t);
  Ball v = septic_integral(first_pair, t);
  Ball z = septic_integral(second_pair, t);
  check_lt(magnitude(cm-u+w)*scale, Ball(1)/10000000);
  check_lt(magnitude(scale*u/w-
    integer("417588368281454568946070485780515129194599175317")), Ball(1)/2);
  check_lt(magnitude(scale*v/w-
    integer("112047587574987460493426788987505421820422415595")), Ball(1)/2);
  check_lt(magnitude(scale*z/w-
    integer("18196573134502182648324465122102934757373902408")), Ball(1)/2);
  cm.print("septic CM imaginary logarithm");
  u.print("first elliptic integral");
  v.print("second elliptic integral");
  z.print("third elliptic integral");
  w.print("imaginary period");
}
} // namespace

int main() {
  try {
    verify_septic();
    flint_cleanup();
  } catch (const exception &e) {
    cerr << e.what() << endl;
    return 1;
  }
}

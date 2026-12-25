// Directed real balls for cassels-congruent-analytic.md.
// Build with g++ -std=c++20 -O2 -Wall -Wextra and -lflint -lgmp -lmpfr.
#include <flint/arb.h>
#include <flint/arb_hypgeom.h>
#include <flint/fmpz.h>
#include <algorithm>
#include <array>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <vector>

namespace {
constexpr slong prec = 384;
constexpr int order = 30;
static_assert(sizeof(slong) >= 8);
struct Ball {
    arb_t x;
    Ball() { arb_init(x); }
    ~Ball() { arb_clear(x); }
    Ball(const Ball&) = delete;
    Ball& operator=(const Ball&) = delete;
};
struct Integer {
    fmpz_t x;
    Integer() { fmpz_init(x); }
    ~Integer() { fmpz_clear(x); }
    Integer(const Integer&) = delete;
    Integer& operator=(const Integer&) = delete;
};
void check(bool ok) {
    if (!ok) throw std::runtime_error("check failed");
}
void show(const char* name, const Ball& value) {
    check(arb_is_finite(value.x));
    std::cout << name << " ";
    arb_printn(value.x, 45, 0);
    std::cout << "\n";
}
std::vector<int> character(int n) {
    std::vector<int> chi(n, 1);
    int r = n;
    for (int p = 3; p <= r; p += 2) {
        if (r % p) continue;
        r /= p;
        check(r % p != 0);
        std::vector<int> sym(p, -1);
        sym[0] = 0;
        for (int x = 1; x < p; ++x) sym[(x*x)%p] = 1;
        for (int a = 0; a < n; ++a) chi[a] *= sym[a%p];
    }
    check(r == 1 && chi[2] == -1);
    return chi;
}
void derivative(Ball& value, int n) {
    check(n == 5 || n == 210045);
    const int M = 100*n;
    auto chi = character(n);
    std::vector<slong> coeff((M+1)/2, 0);
    for (int x = 1; x*x <= M; x += 2)
        for (int y = 0; x*x + y*y <= M; y += 2) {
            int m = x*x + y*y;
            coeff[m/2] += x*((x+y)%4 == 1 ? 1 : -1)*(y ? 2 : 1);
        }
    Ball h, temp;
    arb_const_pi(h.x, prec);
    arb_sqrt_ui(temp.x, 8, prec);
    arb_div(h.x, h.x, temp.x, prec);
    arb_div_ui(h.x, h.x, n, prec);
    std::array<Integer, order+1> moments;
    Integer power;
    Ball center, ei, w, poisson, partial, bj, term, sum;
    int blocks = 0;
    for (int a = 1, b; a <= M; a = b+1) {
        b = std::min(M, a+a/32);
        int c2 = a+b;
        check((b-a)*64 <= c2);
        for (auto& e : moments) fmpz_zero(e.x);
        for (int m = a|1; m <= b; m += 2) {
            slong v = coeff[m/2] * chi[m%n];
            if (!v) continue;
            check(std::abs(v) <= 2*m);
            fmpz_set_si(power.x, v);
            for (int j = 0; j <= order; ++j) {
                fmpz_add(moments[j].x, moments[j].x, power.x);
                fmpz_mul_si(power.x, power.x, 2*m-c2);
            }
        }
        ++blocks;
        arb_mul_ui(center.x, h.x, c2, prec);
        arb_mul_2exp_si(center.x, center.x, -1);
        arb_neg(temp.x, center.x);
        arb_hypgeom_ei(ei.x, temp.x, prec);
        arb_neg(ei.x, ei.x);
        arb_exp(poisson.x, temp.x, prec);
        arb_set(partial.x, poisson.x);
        arb_set(bj.x, ei.x);
        arb_set_ui(w.x, 2);
        arb_div_ui(w.x, w.x, c2, prec); // 1/c
        arb_zero(sum.x);
        for (int j = 0; j <= order; ++j) {
            if (j) {
                arb_div_ui(term.x, partial.x, j, prec);
                if (j & 1) arb_neg(term.x, term.x);
                arb_sub(bj.x, term.x, bj.x, prec);
                arb_mul(poisson.x, poisson.x, center.x, prec);
                arb_div_ui(poisson.x, poisson.x, j, prec);
                arb_add(partial.x, partial.x, poisson.x, prec);
                arb_div_ui(w.x, w.x, c2, prec);
            }
            arb_mul(term.x, bj.x, w.x, prec);
            arb_addmul_fmpz(sum.x, term.x, moments[j].x, prec);
        }
        arb_add(value.x, value.x, sum.x, prec);
    }
    arb_mul_2exp_si(value.x, value.x, 1);
    arb_add_error_2exp_si(value.x, -124); // combined series and tail
    std::cout << "terms through " << M << ", blocks " << blocks << "\n";
    check(arb_is_positive(value.x));
}
void height(Ball& value, int n, int X) {
    const slong g = std::gcd(n, X);
    check(X > 4*n && X%2 == 1);
    using Wide = __int128;
    const Wide square = Wide(X)*X;
    const Wide shift = Wide(16)*n*n;
    Wide a = (square+shift)*(square+shift);
    Wide b = Wide(16)*X*(square-shift);
    while (b != 0) {
        Wide r = a%b;
        a = b; b = r;
    }
    check(a == Wide(g)*g*g*g);
    Ball u, v, numerator, denominator, temp;
    arb_set_ui(value.x, X/g);
    arb_log(value.x, value.x, prec);
    arb_set_ui(u.x, 4*n);
    arb_div_ui(u.x, u.x, X, prec);
    constexpr int steps = 72;
    for (int i = 0; i < steps; ++i) {
        arb_sqr(v.x, u.x, prec);
        arb_add_ui(denominator.x, v.x, 1, prec);
        arb_log(temp.x, denominator.x, prec);
        arb_mul_2exp_si(temp.x, temp.x, -1-2*i);
        arb_add(value.x, value.x, temp.x, prec);
        arb_sqr(denominator.x, denominator.x, prec);
        arb_neg(temp.x, v.x);
        arb_add_ui(temp.x, temp.x, 1, prec);
        arb_mul(numerator.x, u.x, temp.x, prec);
        arb_mul_2exp_si(numerator.x, numerator.x, 2);
        arb_div(u.x, numerator.x, denominator.x, prec);
    }
    arb_add_error_2exp_si(value.x, -2*steps);
    arb_set_ui(temp.x, 4*n);
    arb_log(temp.x, temp.x, prec);
    check(arb_lt(value.x, temp.x));
}
void curve(Ball& quotient, int n, int X, int tamagawa) {
    Ball d, h, omega, a, b, t;
    std::cout << "parameter " << n << "\n";
    derivative(d, n);
    height(h, n, X);
    arb_sqrt_ui(a.x, n, prec);
    arb_sqrt_ui(b.x, 2*n, prec);
    arb_agm(t.x, a.x, b.x, prec);
    arb_const_pi(omega.x, prec);
    arb_mul_2exp_si(omega.x, omega.x, 1);
    arb_div(omega.x, omega.x, t.x, prec);
    arb_mul(t.x, h.x, omega.x, prec);
    arb_mul_ui(t.x, t.x, tamagawa, prec);
    arb_mul_2exp_si(quotient.x, d.x, 4);
    arb_div(quotient.x, quotient.x, t.x, prec);
    show("derivative", d);
    show("full height", h);
    show("full period", omega);
    show("normalized rational leading term", quotient);
}
}
int main() try {
    std::cout.setf(std::ios::unitbuf);
    Ball q1, q2, field, error;
    curve(q1, 5, 25, 8);
    curve(q2, 210045, 2658225, 2048);
    arb_mul(field.x, q1.x, q2.x, prec);
    arb_mul_2exp_si(field.x, field.x, 2);
    show("normalized quadratic field leading term", field);
    arb_sub_ui(error.x, field.x, 4, prec);
    show("difference from 4", error);
    check(arb_contains_zero(error.x) && arb_rel_accuracy_bits(field.x) >= 100);
}
catch (const std::exception& e) {
    std::cerr << e.what() << "\n";
    return 1;
}

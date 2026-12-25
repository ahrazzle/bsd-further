// Certificate of deg(phi)/c_phi^2 for y^2=x(x-10)(x-17).
// Build with C++17, FLINT 3, GMP and MPFR.
#include <flint/arb.h>
#include <iostream>
#include <stdexcept>
#include <vector>

namespace {
constexpr int N = 19040;
constexpr int cutoff = 40000;
constexpr slong prec = 176;
struct Real {
    arb_t x;
    Real() { arb_init(x); }
    ~Real() { arb_clear(x); }
    Real(const Real&) = delete;
    Real& operator=(const Real&) = delete;
};
void verify(bool ok, const char* msg) {
    if (!ok) throw std::runtime_error(msg);
}
void report(const char* name, const Real& r) {
    std::cout << name << ' ';
    arb_printn(r.x, 22, 0);
    std::cout << '\n';
}
int trace(int p) {
    if (p == 2) return 0;
    std::vector<int> chi(p, -1);
    chi[0] = 0;
    for (int x = 1; x <= (p-1)/2; ++x) chi[x*x % p] = 1;
    int a = 0;
    for (long x = 0; x < p; ++x) {
        long t = x*(x-10)*(x-17);
        a -= chi[(t % p + p) % p];
    }
    return a;
}
std::vector<long> coefficients() {
    std::vector<long> a(cutoff+1), b(cutoff+1);
    std::vector<int> least(cutoff+1);
    a[1] = 1;
    for (int n = 2; n <= cutoff; ++n) {
        if (!least[n]) {
            for (int k = n; k <= cutoff; k += n)
                if (!least[k]) least[k] = n;
            a[n] = trace(n);
            verify(a[n]*a[n] <= 4*n, "prime coefficient bound");
        } else {
            int p = least[n], m = n/p;
            a[n] = a[p]*a[m];
            if (N%p && m%p == 0) a[n] -= p*a[m/p];
        }
    }
    verify(a[2] == 0 && a[3] == 0 && a[5] == -1 &&
           a[7] == -1 && a[17] == -1, "small coefficients");
    // n b_n = sum over n=d j^2 k, d | rad(N), of d j^2 a_k^2.
    for (long d = 1; d <= 1190; ++d) if (1190 % d == 0) {
        for (long j = 1; d*j*j <= cutoff; ++j) {
            long t = d*j*j;
            for (int k = 1; t*k <= cutoff; ++k) b[t*k] += t*a[k]*a[k];
        }
    }
    return b;
}
void check() {
    static_assert(sizeof(long) >= 8, "requires 64-bit long");
    auto b = coefficients();
    Real pi, scale, y, z2, logarg, aux, rk, term, res, v, a, c, d, area, ans;
    Real h[100];
    arb_const_pi(pi.x, prec);
    arb_sqr(scale.x, pi.x, prec);
    arb_mul_2exp_si(scale.x, scale.x, 4);
    arb_div_ui(scale.x, scale.x, N, prec);
    arb_const_euler(h[0].x, prec);
    arb_neg(h[0].x, h[0].x);
    for (int k = 1; k < 100; ++k) {
        arb_one(v.x);
        arb_div_ui(v.x, v.x, k, prec);
        arb_add(h[k].x, h[k-1].x, v.x, prec);
    }
    for (int n = 1; n <= cutoff; ++n) {
        if (!b[n]) continue;
        arb_mul_ui(y.x, scale.x, n, prec);
        arb_mul_2exp_si(z2.x, y.x, 2);
        arb_log(logarg.x, y.x, prec);
        arb_mul_2exp_si(logarg.x, logarg.x, -1);
        arb_zero(term.x);
        for (int k = 99; k >= 0; --k) {
            arb_mul(term.x, term.x, y.x, prec);
            arb_div_ui(term.x, term.x, (k+1)*(k+1), prec);
            arb_sub(rk.x, h[k].x, logarg.x, prec);
            arb_add_ui(aux.x, z2.x, 2*k, prec);
            arb_addmul(term.x, rk.x, aux.x, prec);
            arb_sub_ui(term.x, term.x, 1, prec);
        }
        arb_add_error_2exp_si(term.x, -180);
        arb_mul_si(term.x, term.x, b[n], prec);
        arb_div_ui(term.x, term.x, n, prec);
        arb_add(res.x, res.x, term.x, prec);
    }
    report("partial residue", res);
    arb_add_error_2exp_si(res.x, -10);
    arb_sqrt_ui(a.x, 17, prec);
    arb_sqrt_ui(c.x, 7, prec);
    arb_sqrt_ui(d.x, 10, prec);
    arb_agm(c.x, a.x, c.x, prec);
    arb_agm(d.x, a.x, d.x, prec);
    arb_mul(area.x, c.x, d.x, prec);
    arb_sqr(v.x, pi.x, prec);
    arb_div(area.x, v.x, area.x, prec);
    report("period area", area);
    arb_mul(ans.x, pi.x, res.x, prec);
    arb_mul_2exp_si(ans.x, ans.x, 3);
    arb_div(ans.x, ans.x, area.x, prec);
    report("degree divided by Manin constant squared", ans);
    arb_sub_ui(ans.x, ans.x, 3072, prec);
    arb_abs(ans.x, ans.x);
    arb_mul_2exp_si(ans.x, ans.x, 4);
    arb_one(v.x);
    verify(arb_lt(ans.x, v.x), "error exceeds 1/16");
}
}
int main() {
    check();
    flint_cleanup();
    std::cout << "ok\n";
}

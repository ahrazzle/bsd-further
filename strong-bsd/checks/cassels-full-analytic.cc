// Rigorous real symbol sums, cassels-full-analytic.md.
#include <flint/acb_dft.h>
#include <flint/arb.h>
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <fstream>
#include <string>
#include <numeric>
#include <stdexcept>
#include <vector>

namespace {
constexpr int N = 19040, target = 4822161, cutoff = 20*N;
constexpr slong prec = 512;
struct Ball {
    arb_t x;
    Ball() { arb_init(x); }
    ~Ball() { arb_clear(x); }
    Ball(const Ball&) = delete;
    Ball& operator=(const Ball&) = delete;
};
void check(bool ok, const char* where) {
    if (!ok) throw std::runtime_error(where);
}
void show(const char* label, const Ball& a) {
    check(arb_is_finite(a.x), label);
    std::cout << label << " ";
    arb_printn(a.x, 46, 0);
    std::cout << '\n';
}
int residue_sum(int p) {
    // For x^3-27x^2+170x, f(0)=0, first difference at zero 144,
    // second difference -48, third difference 6.
    std::vector<int8_t> symbol(p, -1);
    symbol[0] = 0;
    for (int j = 1; j <= (p-1)/2; ++j) symbol[slong(j)*j%p] = 1;
    int value = 0, a = 144%p, b = (p-48%p)%p, total = 0, c = 6%p;
    for (int x = 0; x < p; ++x) {
        total -= symbol[value];
        value += a; if (value >= p) value -= p;
        a += b; if (a >= p) a -= p;
        b += c; if (b >= p) b -= p;
    }
    return total;
}
std::vector<int> coefficients() {
    std::vector<int> spf(cutoff+1), a(cutoff+1);
    a[1] = 1;
    for (int m = 3; m <= cutoff; m += 2) {
        if (!spf[m]) {
            for (int t = m; t <= cutoff; t += 2*m)
                if (!spf[t]) spf[t] = m;
            a[m] = residue_sum(m);
            check(a[m]*a[m] <= 4*m, "Hasse");
        } else {
            int p = spf[m];
            a[m] = a[p]*a[m/p];
            if (N%p && (m/p)%p == 0) a[m] -= p*a[m/p/p];
        }
    }
    std::cout << "a5 a7 a17 " << a[5] << ' ' << a[7] << ' ' << a[17] << '\n';
    return a;
}
void real_period(Ball& omega) {
    Ball a,b,t;
    arb_sqrt_ui(a.x, 17, prec);
    arb_sqrt_ui(b.x, 7, prec);
    arb_agm(t.x, a.x, b.x, prec);
    arb_const_pi(omega.x, prec);
    arb_mul_2exp_si(omega.x, omega.x, 1);
    arb_div(omega.x, omega.x, t.x, prec);
    show("period", omega);
}
void root_and_base(const std::vector<int>& coeff, Ball& leading) {
    Ball h, v, q, power, L, f, temp, x, gamma, pi, p2, term, logx, jvalue;
    arb_const_pi(pi.x, prec);
    arb_const_euler(gamma.x, prec);
    arb_sqr(p2.x, pi.x, prec);
    arb_div_ui(p2.x, p2.x, 12, prec);
    arb_sqrt_ui(v.x, N, prec);
    arb_div(h.x, pi.x, v.x, prec);
    arb_mul_2exp_si(h.x, h.x, 1);
    arb_neg(q.x, h.x);
    arb_exp(q.x, q.x, prec);
    arb_one(power.x);
    for (int m = 1; m <= 3000; ++m) {
        arb_mul(power.x, power.x, q.x, prec);
        if (!coeff[m]) continue;
        arb_mul_si(temp.x, power.x, coeff[m], prec);
        arb_add(f.x, f.x, temp.x, prec);
        arb_div_ui(temp.x, temp.x, m, prec);
        arb_add(L.x, L.x, temp.x, prec);
        arb_mul_ui(x.x, h.x, m, prec);
        arb_log(logx.x, x.x, prec);
        arb_add(logx.x, logx.x, gamma.x, prec);
        arb_sqr(jvalue.x, logx.x, prec);
        arb_mul_2exp_si(jvalue.x, jvalue.x, -1);
        arb_add(jvalue.x, jvalue.x, p2.x, prec);
        arb_one(term.x);
        for (int j = 1; j <= 650; ++j) {
            arb_mul(term.x, term.x, x.x, prec);
            arb_div_ui(term.x, term.x, j, prec);
            arb_neg(term.x, term.x);
            arb_div_ui(temp.x, term.x, j*j, prec);
            arb_add(jvalue.x, jvalue.x, temp.x, prec);
        }
        arb_add_error_2exp_si(jvalue.x, -320);
        arb_mul_si(temp.x, jvalue.x, coeff[m], prec);
        arb_div_ui(temp.x, temp.x, m, prec);
        arb_add(leading.x, leading.x, temp.x, prec);
    }
    arb_add_error_2exp_si(f.x, -165);
    show("f(i/sqrt(N))", f);
    check(!arb_contains_zero(f.x), "Fricke sign");
    arb_mul_2exp_si(L.x, L.x, 1);
    arb_add_error_2exp_si(L.x, -165);
    show("rational central value", L);
    check(arb_contains_zero(L.x), "rational central value");
    arb_mul_2exp_si(leading.x, leading.x, 1);
    arb_add_error_2exp_si(leading.x, -165);
    show("folded second moment", leading);
    check(arb_is_positive(leading.x), "positive second moment");
}
int eigen(int Q, const std::vector<int>& coeff) {
    int v = -1;
    for (int p : {5,7,17}) if (Q%p) v *= -coeff[p];
    check(std::abs(v)==1, "Atkin-Lehner sign");
    return v;
}
struct Cusps {
    std::array<int,N> width{}, inv{};
    std::vector<std::vector<slong>> weights;
    slong edges = 0, units = 0;
    Cusps() : weights(N+1) {
        for (int i = 0; i < N; ++i) {
            if (!(i%2)) continue;
            int Q = N/std::gcd(i,N);
            width[i] = Q;
            weights[Q].resize(Q);
            int a = i, b = Q, u = 1, v = 0;
            while (b) {
                int r = a/b;
                a -= r*b; std::swap(a,b);
                u -= r*v; std::swap(u,v);
            }
            inv[i] = (u%Q+Q)%Q;
            check((i*inv[i])%Q == 1, "inverse");
        }
    }
    inline void add(int c, int d, int delta) {
        int i = std::abs(c)%N, Q = width[i];
        int r = slong(inv[i])*std::abs(d)%Q;
        weights[Q][std::min(r, Q-r)] += delta;
    }
    void paths(int D) {
        std::vector<int8_t> chi(D, 1);
        check(target == 3*227*73*97, "twist");
        int totient = 1;
        for (int p : D == target ? std::vector<int>{3,227,73,97} : std::vector<int>{D}) {
            totient *= p-1;
            std::vector<int> s(p,-1);
            s[0] = 0;
            for (int i = 1; i < p; ++i) s[i*i%p] = 1;
            for (int i = 0; i < D; ++i) chi[i] *= s[i%p];
        }
        slong mass = 0;
        for (int a = 1; a <= D/2; ++a) {
            if (!chi[a]) continue;
            int v = D, w = a, prev = 0, last = 1;
            mass += 2*chi[a]; units += 2;
            while (w) {
                int q = prev ? 2*((std::abs(v)+std::abs(w))/(2*std::abs(w)))
                             : 2*(v/(2*w))+1;
                if ((v<0) != (w<0)) q = -q;
                slong t = slong(q)*last+prev;
                check(std::abs(t)<=D && std::abs(t)>std::abs(last) && t%2, "path denominator");
                add(last, t, 2*chi[a]);
                add(t, last, -2*chi[a]);
                ++edges;
                prev = last; last = t;
                int rem = v-q*w;
                check(std::abs(rem)<std::abs(w), "Euclidean step");
                v = w; w = rem;
            }
            check(std::abs(last)==D, "endpoint");
        }
        check(mass==0 && units==totient, "character totals");
        std::cout << "units " << units << " half paths total edges " << edges << '\n';
    }
    void sum(Ball& result, const std::vector<int>& a, const Ball* omega=nullptr, std::ostream* symbols=nullptr) {
        std::vector<arb_ptr> table(N+1,nullptr);
        Ball z, step, power, term, partial;
        for (int Q = 32; Q <= N; ++Q) if (!weights[Q].empty()) {
            acb_ptr v = _acb_vec_init(Q), out = _acb_vec_init(Q);
            arb_const_pi(z.x, prec);
            arb_mul_2exp_si(z.x, z.x, 1);
            arb_div_ui(z.x, z.x, Q, prec);
            arb_neg(z.x, z.x);
            arb_exp(step.x, z.x, prec);
            arb_one(power.x);
            for (int m = 1; m <= 20*Q; ++m) {
                arb_mul(power.x, power.x, step.x, prec);
                if (!a[m]) continue;
                arb_mul_si(term.x, power.x, a[m], prec);
                arb_div_ui(term.x, term.x, m, prec);
                arb_add(acb_realref(v+m%Q), acb_realref(v+m%Q), term.x, prec);
            }
            acb_dft(out, v, Q, prec);
            if (omega) {
                table[Q] = _arb_vec_init(Q/2+1);
                int eps = eigen(Q,a);
                for (int j = 0; j <= Q/2; ++j) {
                    arb_ptr entry = table[Q]+j;
                    arb_set(entry,acb_realref(out+j));
                    arb_add_error_2exp_si(entry,-160);
                    arb_mul_si(entry,entry,512*eps,prec);
                    arb_div(entry,entry,omega->x,prec);
                }
            }
            arb_zero(partial.x);
            for (int r = 0; r <= Q/2; ++r) if (weights[Q][r]) {
                arb_add_error_2exp_si(acb_realref(out+r), -160);
                arb_addmul_si(partial.x, acb_realref(out+r), weights[Q][r], prec);
            }
            arb_addmul_si(result.x, partial.x, eigen(Q,a), prec);
            _acb_vec_clear(v,Q); _acb_vec_clear(out,Q);
        }
        if (omega) {
            auto item = [&](int c, int d) {
                int Q = width[c], j = (d*inv[c])%Q;
                return table[Q]+std::min(j,Q-j);
            };
            int checked = 0, nonzero = 0;
            slong common = 0;
            Ball edge, near, tol;
            arb_one(tol.x);
            arb_mul_2exp_si(tol.x,tol.x,-135);
            fmpz_t integer;
            fmpz_init(integer);
            for (int c = 1; c < N; c += 32) {
                if ((c%5)>1 || (c%7)>1 || (c%17)>1) continue;
                int g = std::gcd(c,N);
                for (int d = 1; d < N; d += 2) {
                    if ((d-1)%g) continue;
                    arb_sub(edge.x,item(d,c),item(c,d),prec);
                    arb_set(near.x,edge.x);
                    arb_add_error_2exp_si(near.x,-136);
                    if (!arb_get_unique_fmpz(integer,near.x)) {
                        show("unrounded edge",edge);
                        throw std::runtime_error("edge rounding");
                    }
                    arb_sub_fmpz(near.x,edge.x,integer,prec);
                    arb_abs(near.x,near.x);
                    check(arb_lt(near.x,tol.x),"rounding error");
                    check(fmpz_fits_si(integer),"symbol size");
                    slong scaled = fmpz_get_si(integer);
                    check(scaled % 256 == 0,"integral symbol");
                    if (symbols) *symbols << c << ' ' << d << ' ' << scaled/256 << '\n';
                    common = std::gcd(common,scaled);
                    nonzero += !fmpz_is_zero(integer);
                    ++checked;
                }
            }
            fmpz_clear(integer);
            for (int Q = 1; Q <= N; ++Q) if (table[Q]) _arb_vec_clear(table[Q],Q/2+1);
            check(checked == 13824,"odd cusp coverage");
            std::cout << "rounded " << checked << ", nonzero " << nonzero
                      << ", gcd " << common << '\n';
        }
        show("sqrt(D) L(twist,1)",result);

    }
};
void height(Ball& out, int x) {
    // Work from the first double, on the unbounded real component.
    slong X = (x*x-170)*(x*x-170);
    slong Z = 4*x*(x-10)*(x-17);
    slong g = std::gcd(X,Z);
    X /= g; Z /= g;
    check(X > 17*Z && Z%4==0, "first double");
    arb_set_ui(out.x, X);
    arb_log(out.x, out.x, prec);
    Ball u,f,a,b,tmp;
    arb_set_ui(u.x, Z);
    arb_div_ui(u.x, u.x, X, prec);
    for (int j = 0; j < 88; ++j) {
        arb_sqr(f.x, u.x, prec);
        arb_mul_si(f.x, f.x, -170, prec);
        arb_add_ui(f.x, f.x, 1, prec);
        arb_log(tmp.x, f.x, prec);
        arb_mul_2exp_si(tmp.x, tmp.x,-1-2*j);
        arb_add(out.x,out.x,tmp.x,prec);
        arb_mul_si(a.x, u.x, -10, prec);
        arb_add_ui(a.x, a.x, 1, prec);
        arb_mul_si(b.x, u.x, -17, prec);
        arb_add_ui(b.x, b.x, 1, prec);
        arb_mul(a.x, a.x, b.x, prec);
        arb_mul(a.x, a.x, u.x, prec);
        arb_mul_2exp_si(a.x, a.x, 2);
        arb_sqr(f.x, f.x, prec);
        arb_div(u.x, a.x, f.x, prec);
    }
    arb_add_error_2exp_si(out.x,-176);
    arb_mul_2exp_si(out.x,out.x,-2);
    show("height",out);
}
void regulator(Ball& r) {
    Ball p,q,sum,t,bound;
    height(p,1); height(q,8); height(sum,18);
    arb_sub(sum.x,sum.x,p.x,prec);
    arb_sub(sum.x,sum.x,q.x,prec);
    arb_mul_2exp_si(sum.x,sum.x,-1);
    arb_sqr(t.x,sum.x,prec);
    arb_mul(r.x,p.x,q.x,prec);
    arb_sub(r.x,r.x,t.x,prec);
    arb_set_ui(t.x,68);
    arb_log(bound.x,t.x,prec);
    arb_set_ui(t.x,119);
    arb_div_ui(t.x,t.x,289,prec);
    arb_log(t.x,t.x,prec);
    arb_mul_ui(t.x,t.x,2,prec);
    arb_div_ui(t.x,t.x,3,prec);
    arb_add(bound.x,bound.x,t.x,prec);
    arb_mul_2exp_si(bound.x,bound.x,-2);
    show("height lower bound",bound);
    show("regulator",r);
    check(arb_is_positive(bound.x) && arb_is_positive(r.x), "regulator signs");
    arb_sqr(t.x,bound.x,prec);
    arb_mul_ui(t.x,t.x,27,prec);
    arb_mul_2exp_si(t.x,t.x,-2);
    check(arb_lt(r.x,t.x), "lattice saturation");
}
void small_check(int p, const std::vector<int>& a) {
    std::cout << "control " << p << '\n';
    Cusps paths;
    paths.paths(p);
    Ball x, direct, q, tmp, power, symbolic;
    paths.sum(symbolic,a);
    std::vector<int> chi(p,-1);
    chi[0] = 0;
    for (int j = 1; j<p; ++j) chi[j*j%p] = 1;
    check(chi[N%p]==1 && p%4==1 && 3000*p <= cutoff, "control sign");
    arb_sqrt_ui(x.x,N,prec);
    arb_mul_ui(x.x,x.x,p,prec);
    arb_const_pi(q.x,prec);
    arb_mul_si(q.x,q.x,-2,prec);
    arb_div(q.x,q.x,x.x,prec);
    arb_exp(q.x,q.x,prec);
    arb_one(power.x);
    for (int m=1; m<=3000*p; ++m) {
        arb_mul(power.x,power.x,q.x,prec);
        if (!a[m] || !chi[m%p]) continue;
        arb_mul_si(tmp.x,power.x,2*a[m]*chi[m%p],prec);
        arb_div_ui(tmp.x,tmp.x,m,prec);
        arb_add(direct.x,direct.x,tmp.x,prec);
    }
    arb_sqrt_ui(x.x,p,prec);
    arb_mul(direct.x,direct.x,x.x,prec);
    arb_add_error_2exp_si(direct.x,-160);
    show("direct control",direct);
    check(arb_overlaps(direct.x,symbolic.x),"path comparison");
}
}
int main(int argc, char** argv) try {
    std::cout.setf(std::ios::unitbuf);
    std::ofstream file;
    check(argc == 1 || (argc==3 && std::string(argv[1])=="--table"),"arguments");
    if (argc==3) {
        check(!std::ifstream(argv[2]).good(), "choose an unused table path");
        file.open(argv[2]);
        check(file.good(),"table output");
    }
    auto a = coefficients();
    Ball base, omega, twist, value;
    root_and_base(a, base);
    real_period(omega);
    Ball r, analytic, diff;
    regulator(r);
    arb_div(analytic.x,base.x,omega.x,prec);
    arb_div(analytic.x,analytic.x,r.x,prec);
    show("base normalized coefficient",analytic);
    for (int p : {29,41,53,101}) small_check(p,a);
    Cusps paths;
    paths.paths(target);
    paths.sum(twist,a,&omega,argc==3 ? &file : nullptr);
    if (argc==3) {
        file.close();
        check(file.good(),"table close");
    }
    arb_div(value.x,twist.x,omega.x,prec);
    show("twist L/period",value);
    check(arb_is_positive(value.x),"twist nonvanishing");
    arb_mul(analytic.x,analytic.x,value.x,prec);
    arb_div_ui(analytic.x,analytic.x,64,prec);
    show("field normalized coefficient",analytic);
    arb_sub_ui(diff.x,analytic.x,16,prec);
    show("difference from 16",diff);
    check(arb_contains_zero(diff.x) && arb_rel_accuracy_bits(analytic.x)>115,"final comparison");
} catch (const std::exception& e) {
    std::cerr << e.what() << '\n';
    return 1;
}

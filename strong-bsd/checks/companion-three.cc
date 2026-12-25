// Imaginary period table and the odd character at conductor 27.
// See companion-three.md. The signed denominators in edge() matter.
#include <flint/acb_dft.h>
#include <flint/arb.h>
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <vector>

namespace {
constexpr int N=19040, D=15121, M=27*D, precision=384;
void require(bool test, const char* what) {
    if (!test) throw std::runtime_error(what);
}
struct Real {
    arb_t x;
    Real() { arb_init(x); }
    ~Real() { arb_clear(x); }
    Real(const Real&)=delete;
    Real& operator=(const Real&)=delete;
};
std::vector<int8_t> legendre(int p) {
    std::vector<int8_t> v(p,-1);
    v[0]=0;
    for (int j=1; j<=p/2; ++j) v[int64_t(j)*j%p]=1;
    return v;
}
int trace(int p) {
    const auto v=legendre(p);
    int z=0, b=144%p, c=(p-48%p)%p, d=6%p, a=0;
    for (int x=0; x<p; ++x) {
        a-=v[z];
        z+=b; if (z>=p) z-=p;
        b+=c; if (b>=p) b-=p;
        c+=d; if (c>=p) c-=p;
    }
    return a;
}
std::vector<int> coefficients() {
    constexpr int limit=20*N;
    std::vector<int> a(limit+1), prime(limit+1);
    a[1]=1;
    for (int n=3;n<=limit;n+=2) {
        if (!prime[n]) {
            a[n]=trace(n);
            require(int64_t(a[n])*a[n]<=4*n,"trace");
            for (int m=n;m<=limit;m+=2*n) if (!prime[m]) prime[m]=n;
        } else {
            int p=prime[n];
            a[n]=a[n/p]*a[p];
            if (N%p && n/p%p==0) a[n]-=p*a[n/p/p];
        }
    }
    require(a[3]==0 && a[5]==-1 && a[7]==-1 && a[17]==-1,"local data");
    return a;
}
int mod(int n,int q) { return (n%q+q)%q; }
struct Row { int q=0, inverse=0; };
struct Paths {
    std::array<Row,N> rows{};
    std::vector<std::vector<int>> rounded;
    int64_t edges=0;
    Paths():rounded(N+1) {
        for (int c=1;c<N;c+=2) {
            int q=N/std::gcd(N,c);
            int a=c,b=q,u=1,v=0;
            while (b) {
                int k=a/b;
                a-=k*b;std::swap(a,b);
                u-=k*v;std::swap(u,v);
            }
            rows[c]={q,mod(u,q)};
            require(c*rows[c].inverse%q==1,"inverse");
            if (rounded[q].empty()) rounded[q].assign(q,100);
        }
    }
    void build(const std::vector<int>& a) {
        Real omega,x,y,t,e,r,tol;
        arb_sqrt_ui(x.x,17,precision);
        arb_sqrt_ui(y.x,10,precision);
        arb_agm(t.x,x.x,y.x,precision);
        arb_const_pi(omega.x,precision);
        arb_div(omega.x,omega.x,t.x,precision);
        require(arb_is_positive(omega.x),"imaginary period");
        std::cout<<"Imaginary period ";
        arb_printn(omega.x,24,0);
        std::cout<<'\n';
        std::vector<arb_ptr> table(N+1,nullptr);
        for (int q=32;q<=N;++q) if (!rounded[q].empty()) {
            acb_ptr v=_acb_vec_init(q), w=_acb_vec_init(q);
            arb_const_pi(t.x,precision);
            arb_mul_si(t.x,t.x,-2,precision);
            arb_div_ui(t.x,t.x,q,precision);
            arb_exp(t.x,t.x,precision);
            arb_one(x.x);
            for (int j=1;j<=20*q;++j) {
                arb_mul(x.x,x.x,t.x,precision);
                if (!a[j]) continue;
                arb_mul_si(y.x,x.x,a[j],precision);
                arb_div_ui(y.x,y.x,j,precision);
                arb_add(acb_realref(v+j%q),acb_realref(v+j%q),y.x,precision);
            }
            acb_dft(w,v,q,precision);
            table[q]=_arb_vec_init(q);
            for (int j=0;j<q;++j) {
                // Reverse the DFT frequency to use positive complex exponents.
                auto value=table[q]+j;
                arb_set(value,acb_imagref(w+(q-j)%q));
                arb_add_error_2exp_si(value,-160);
                arb_div(value,value,omega.x,precision);
            }
            _acb_vec_clear(v,q);_acb_vec_clear(w,q);
        }
        auto item=[&](int c,int d) {
            auto [q,b]=rows[c];
            return table[q]+b*d%q;
        };
        arb_one(tol.x);
        arb_mul_2exp_si(tol.x,tol.x,-143);
        fmpz_t k;
        fmpz_init(k);
        int count=0, nonzero=0;
        for (int c=1;c<N;c+=32) {
            if (c%5>1 || c%7>1 || c%17>1) continue;
            int g=std::gcd(c,N), q=N/g;
            for (int d=1;d<N;d+=2) if ((d-1)%g==0) {
                arb_add(e.x,item(c,d),item(d,c),precision);
                arb_set(r.x,e.x);
                arb_add_error_2exp_si(r.x,-144);
                require(arb_get_unique_fmpz(k,r.x),"rounding");
                arb_sub_fmpz(r.x,e.x,k,precision);
                arb_abs(r.x,r.x);
                require(arb_lt(r.x,tol.x) && fmpz_fits_si(k),"error");
                auto b=fmpz_get_si(k);
                require(b>=-5 && b<=5 && rounded[q][d%q]==100,"entry");
                rounded[q][d%q]=int(b);
                ++count; nonzero+=b!=0;
            }
        }
        fmpz_clear(k);
        for (int q=1;q<=N;++q) if (table[q]) {
            for (int i=1;i<q;i+=2) {
                require(rounded[q][i]!=100,"missing edge");
                require(rounded[q][i]==-rounded[q][q-i],"reflection");
            }
            _arb_vec_clear(table[q],q);
        }
        require(count==13824,"coverage");
        std::cout<<"Rounded "<<count<<", nonzero "<<nonzero<<'\n';
    }
    int edge(int terminal,int initial) const {
        const auto [q,b]=rows[mod(terminal,N)];
        return rounded[q][b*mod(initial,q)%q];
    }
    int64_t path(int m,int a) {
        int v=m,w=a,prev=0,last=1,det=1;
        int64_t total=0;
        while (w) {
            int q=prev ? 2*((std::abs(v)+std::abs(w))/(2*std::abs(w)))
                       : 2*(v/(2*w))+1;
            if ((v<0)!=(w<0)) q=-q;
            int64_t next=int64_t(q)*last+prev;
            require(std::abs(next)>std::abs(last) && std::abs(next)<=m && next%2,"denominator");
            total+=edge(int(next),det*last);
            ++edges;
            det=-det; prev=last; last=int(next);
            int t=v-q*w;
            require(std::abs(t)<std::abs(w),"Euclidean division");
            v=w;w=t;
        }
        require(std::abs(last)==m,"endpoint");
        return total;
    }
};
using Vector=std::array<int64_t,9>;
void print(const char* label,const Vector& v) {
    std::cout<<label;
    for (auto a:v) std::cout<<' '<<a;
    std::cout<<'\n';
}
}
int main() try {
    for (int i=2;i*i<=D;++i) require(D%i,"prime D");
    Paths paths;
    paths.build(coefficients());
    require(paths.path(3,1)==4,"nonzero period");
    paths.edges=0;
    std::array<int,27> slots{};
    for (int j=0,x=1;j<9;++j,x=x*4%27) {
        require(slots[x]==0 && slots[27-x]==0,"generator");
        slots[x]=j+1;
        slots[27-x]=-j-1;
    }
    auto chi=legendre(D);
    Vector c{},poly{};
    int units=0;
    for (int a=1;a<=M/2;++a) if (a%3 && a%D) {
        int v=slots[a%27];
        require(v!=0,"unit");
        c[std::abs(v)-1]+=2*(v>0?1:-1)*chi[a%D]*paths.path(M,a);
        units+=2;
    }
    require(units==18*(D-1),"unit count");
    std::cout<<"Units "<<units<<", half-list edges "<<paths.edges<<'\n';
    print("Coefficients",c);
    require(c==Vector{-520,896,-520,744,-448,-224,-224,-448,744},"path sums");
    for (int i=0;i<9;++i) {
        int b=1;
        for (int j=0;j<=i;++j) {
            poly[j]+=b*c[i];
            b=b*(i-j)/(j+1);
        }
    }
    print("Shifted",poly);
    for (int i=0;i<4;++i) require(poly[i]%3==0,"lower terms");
    require(poly[4]%3!=0,"order four");
    std::cout<<"Valuation at a primitive ninth root minus one is 4.\n";
    flint_cleanup();
    return 0;
} catch (const std::exception& e) {
    std::cerr<<e.what()<<'\n';
    return 1;
}

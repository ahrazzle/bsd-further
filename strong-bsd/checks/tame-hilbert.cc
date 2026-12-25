// Signed period sums for the two CM extensions in tame-hilbert.md.
#define main old_companion_main
#include "companion-three.cc"
#undef main
#include <charconv>
#include <fstream>
#include <string_view>
namespace real_periods {
#define main old_prime_main
#include "prime-selmer.cc"
#undef main
}

namespace {
void sums(int d, const real_periods::Periods& real, Paths& imaginary, int end=19) {
    int delta=std::abs(d), r=delta, sign=1;
    require(d%4==1 || d%4==-3,"fundamental discriminant");
    require(std::gcd(delta,N*19)==1 && delta<=50000000,"coprimality and size");
    std::vector<int> primes;
    std::vector<std::vector<int8_t>> chars;
    for (int p=3; r>1; p+=2) if(r%p==0) {
        r/=p;
        require(r%p!=0,"squarefree");
        sign*=p%4==1?1:-1;
        primes.push_back(p);
        chars.push_back(legendre(p));
    }
    require(sign*delta==d,"sign");
    int log[19]={};
    for(int j=0,x=1;j<18;++j,x=2*x%19) log[x]=j%9;
    for(int t:{1,19}) {
        if(t>end) break;
        Vector z{};
        int m=t*delta;
        for(int x=1;x<=m/2;++x) {
            if(t==19 && x%19==0) continue;
            int eta=1;
            for(size_t k=0;k<primes.size();++k) eta*=chars[k][x%primes[k]];
            if(eta) z[log[x%t]]+=eta*(sign>0?real.integral(x,m):imaginary.path(m,x));
        }
        std::cout<<d<<' '<<t;
        for(int k=0;k<(t==1?1:9);++k) std::cout<<' '<<z[k];
        std::cout<<std::endl;
    }
}
}

int main() try {
    real_periods::Periods real;
    Paths imaginary;
    imaginary.build(coefficients());
    require(imaginary.path(3,1)==4,"minus path");
    for (int d:{-3,-1303,3*59,1303*59,4937,3*1303*4937})
        sums(d,real,imaginary);
    flint_cleanup();
    return 0;
} catch (const std::exception& e) {
    std::cerr<<e.what()<<'\n';
    return 1;
}

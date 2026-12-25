// Compare all the coefficients used in the area and twist calculations
// for y^2=x(x-10)(x-17) with direct finite-field counts.
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

constexpr int level = 19040;
constexpr int limit = 12*level;

int trace(int p) {
    if (p == 2) return 0;
    // chi[x] is the quadratic character, including zero at zero.
    // Repeat the first 17 entries cyclically for small primes as well.
    std::vector<signed char> chi(p+17,-1);
    chi[0]=0;
    int square=0;
    for (int j=1;j<=p/2;++j) {
        square+=2*j-1;
        if (square>=p) square-=p;
        chi[square]=1;
    }
    for (int i=0;i<17;++i) chi[p+i]=chi[i];
    // Put x=i+17. At a multiplicative prime the singular point is
    // included in the projective count p+1-a_p.
    int a=0;
    for (int i=0;i<p;++i) a-=chi[i]*chi[i+7]*chi[i+17];
    return a;
}

int main() try {
    std::vector<int> factor(limit+1,0);
    for (int p=2;p<=limit;++p) if (!factor[p])
        for (int j=p;j<=limit;j+=p) factor[j]=p;
    std::vector<long long> a(limit+1);
    a[1]=1;
    int count=0;
    for (int i=1;i<=limit;++i) {
        if (i>1) {
            int p=factor[i], m=i/p;
            if (i==p) {
                a[i]=trace(p);
                ++count;
            } else {
                a[i]=a[p]*a[m];
                if (level%p && m%p==0) a[i]-=p*a[m/p];
            }
        }
        long long b;
        if (std::abs(a[i])>2*i || !(std::cin>>b) || a[i]!=b)
            throw std::runtime_error("missing or incorrect coefficient at "+std::to_string(i));
    }
    if (!(std::cin>>std::ws).eof() || std::cin.bad())
        throw std::runtime_error("extra input or stream error");
    std::cout<<count<<" prime counts and "<<limit<<" coefficients verified.\n";
} catch (const std::exception& e) {
    std::cerr<<e.what()<<'\n';
    return 1;
}

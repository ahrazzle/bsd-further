// g++ -std=c++17 -O3 -Wall -Wextra dyadic-osculation.cc -o dyadic-osculation
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
#ifdef NDEBUG
#error Assertions required
#endif

using i64 = int64_t;
using Vec = std::vector<int>;
using Block = std::vector<Vec>;

int inverse(int x,int p) {
    int y=1;
    for(int i=p-2;i;i>>=1) {
        if(i&1) y=i64(y)*x%p;
        x=i64(x)*x%p;
    }
    return y;
}

Vec product(const Vec& a,const Vec& b,int p) {
    int n=a.size();
    Vec c(n);
    for(int t=0;t<n;t++) {
        i64 s=0;
        for(int i=0;i<=t;i++) s+=i64(a[i])*b[t-i];
        c[t]=s%p;
    }
    return c;
}

void insert(Block& pivots, const Vec& x, int offset, int p) {
    int n=x.size();
    std::vector<i64> v(n);
    for(int k=offset;k<n;k++) v[k]=x[k-offset];
    for(int k=offset;k<n;k++) {
        int b=v[k]%p;
        if(!b) continue;
        Vec& row=pivots[k];
        if(row.empty()) {
            row.resize(n);
            int s=inverse(b,p);
            for(int j=k;j<n;j++) row[j]=(v[j]%p)*s%p;
            assert(row[k]==1);
            return;
        }
        for(int j=k+1;j<n;j++) v[j]+=i64(p-b)*row[j];
    }
    assert(false && "dependent columns or insufficient truncation");
}

void test(int p,int d,int u,const Vec& coeff) {
    int v=16-u, t=d*(d+3)/2, n=t/16+16;
    assert(n<=250 && 16*n<=int(coeff.size()) && 16*n<p);
    Vec a(n),b(n),power(n);
    for(int k=0;k<n;k++) {
        int i=16*k+u,j=16*k+v;
        a[k]=((coeff[i]%p+p)*i64(inverse(i,p)))%p;
        b[k]=((coeff[j]%p+p)*i64(inverse(j,p)))%p;
    }
    std::vector<Block> basis(16,Block(n));
    power[0]=1;
    for(int i=0;i<=d;i++) {
        Vec current=power;
        for(int j=0;j<=d-i;j++) {
            int r=i*u+j*v;
            if(r) insert(basis[r%16],current,r/16,p);
            if(i+j<d) current=product(current,b,p);
        }
        if(i<d) power=product(power,a,p);
    }
    int rank=0;
    for(const auto& block:basis)
        for(const auto& row:block)
            rank+=!row.empty();
    assert(rank==t);
}

int main() {
    int k,m;
    std::cin>>k>>m;
    assert(std::cin && k>0 && k<=4000 && m>0);
    Vec coeff(k);
    for(int& t:coeff) {
        std::cin>>t;
        assert(std::cin && -10000<t && t<10000);
    }
    for(int j=0;j<m;j++) {
        int p,d;
        std::cin>>p>>d;
        assert(std::cin && 5000<p && p<50000 && p%32==17 && 1<=d && d<=84);
        test(p,d,1,coeff);
        test(p,d,3,coeff);
    }
    std::cout<<m<<'\n';
}

// g++ -std=c++17 -O3 -Wall -Wextra dyadic-frames.cc -o dyadic-frames
#include <algorithm>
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
    std::vector<i64> t(n);
    for(int i=0;i<n;i++)
        for(int j=0;j<n-i;j++) t[i+j]+=i64(a[i])*b[j];
    Vec c(n);
    for(int k=0;k<n;k++) c[k]=t[k]%p;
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

struct Test {
    int p,b,d,h,n,t;
    Vec residues,spaces;
    std::vector<Block> basis;
    Block series;

    void count_lower(int first,int left,int offset) {
        for(int i=first;left>1 && i<int(series.size());i++) {
            int power=offset+residues[i];
            assert(--spaces[power%b]>=0);
            count_lower(i,left-1,power);
        }
    }

    void visit(int first,int left,int offset,const Vec& current) {
        for(int i=first;i<int(series.size());i++) {
            int power=offset+residues[i], r=power%b;
            if(left==1 && !spaces[r]) continue;
            if(left==1) --spaces[r];
            Vec x=product(current,series[i],p);
            insert(basis[r],x,power/b,p);
            if(left>1) visit(i,left-1,power,x);
        }
    }

    void run(int u,const Vec& coeff) {
        assert((b==32 || b==64) && 1<=d && d<=16);
        assert(h>0 && n>0 && n<=256 && b*n<=int(coeff.size()) && b*n<p);
        residues.clear();
        series.clear();
        basis.assign(b,Block(n));
        spaces.assign(b,h);
        for(int i=0;i<b;i++) if(i%16==u || i%16==16-u) {
            residues.push_back(i);
            Vec v(n);
            for(int j=0;j<n;j++) {
                int k=i+b*j;
                v[j]=((coeff[k]%p+p)*i64(inverse(k,p)))%p;
            }
            series.push_back(v);
        }
        Vec one(n);
        one[0]=1;
        count_lower(0,d,0);
        visit(0,d,0,one);
        int rank=0;
        for(const auto& block:basis)
            for(const auto& row:block)
                rank+=!row.empty();
        assert(rank==t);
    }
};

int main() {
    int k,m;
    std::cin>>k>>m;
    assert(std::cin && k>0 && k<=16384 && m>0);
    Vec coeff(k);
    for(int& t:coeff) {
        std::cin>>t;
        assert(std::cin && -10000<t && t<10000);
    }
    for(int j=0;j<m;j++) {
        Test s;
        std::cin>>s.p>>s.b>>s.d>>s.h>>s.n>>s.t;
        assert(std::cin && 1777<=s.p && s.p<40000 && s.p%32==17);
        s.run(1,coeff);
        s.run(3,coeff);
    }
    std::cout<<m<<'\n';
}

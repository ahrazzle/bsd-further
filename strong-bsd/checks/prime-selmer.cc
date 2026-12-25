// Prime-order character tests for y^2 = x(x-10)(x-17). See prime-selmer.md.
// Run from the directory containing cassels-period-table.txt.
#include <array>
#include <charconv>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string_view>
#include <vector>

namespace {
constexpr int N=19040, max_q=20000000;
void require(bool test, const char* why) {
    if (!test) throw std::runtime_error(why);
}
int number(std::string_view s) {
    int n=0;
    auto last=s.data()+s.size();
    auto r=std::from_chars(s.data(),last,n);
    require(r.ec==std::errc{} && r.ptr==last && 3<=n && n<=100000,"prime bound");
    return n;
}
bool prime(int n) {
    if (n<2 || n%2==0) return n==2;
    for (int k=3;k*k<=n;k+=2) if (n%k==0) return false;
    return true;
}
int power(int g,int n,int q) {
    int64_t u=1, v=g;
    while (n) {
        if (n%2) u=u*v%q;
        v=v*v%q;
        n/=2;
    }
    return int(u);
}
int generator(int q) {
    int n=q-1;
    std::vector<int> factors;
    for (int d=2;d*d<=n;++d) if (n%d==0) {
        factors.push_back(d);
        do { n/=d; } while (n%d==0);
    }
    if (n>1) factors.push_back(n);
    for (int g=2;g<q;++g) {
        bool ok=true;
        for (int d:factors)
            if (power(g,(q-1)/d,q)==1) { ok=false; break; }
        if (ok) return g;
    }
    throw std::runtime_error("generator");
}
int trace(int q) {
    std::vector<int8_t> symbol(q,-1);
    symbol[0]=0;
    for (int a=1;a<=q/2;++a) symbol[int64_t(a)*a%q]=1;
    int t=0;
    for (int x=0;x<q;++x)
        t-=symbol[x]*symbol[(x+q-10%q)%q]*symbol[(x+q-17%q)%q];
    require(int64_t(t)*t<=4*q,"Hasse");
    return t;
}
struct Row {
    int modulus, inv;
    const int8_t *entry;
};
struct Periods {
    std::vector<std::vector<int8_t>> data;
    std::array<Row,N> row{};
    Periods():data(N+1) {
        std::ifstream f("cassels-period-table.txt");
        require(f.good(),"period file");
        int count=0;
        for (int c=1;c<N;c+=32) {
            if (c%5>1 || c%7>1 || c%17>1) continue;
            int g=std::gcd(c,N), m=N/g;
            data[m].assign(m,100);
            for (int d=1;d<N;d+=2) if ((d-1)%g==0) {
                int i,j,t;
                require(bool(f>>i>>j>>t) && i==c && j==d && -6<=t && t<=6,"table");
                require(data[m][d%m]==100,"duplicate");
                data[m][d%m]=int8_t(t);
                ++count;
            }
            for (int j=1;j<m;j+=2)
                require(data[m][j]!=100 && data[m][j]==data[m][m-j],"reflection");
        }
        f>>std::ws;
        require(count==13824 && f.eof(),"table size");
        for (int c=1;c<N;c+=2) {
            const int m=N/std::gcd(c,N);
            int a=c,b=m,u=1,v=0;
            while (b) {
                int r=a/b;
                a-=r*b;std::swap(a,b);
                u-=r*v;std::swap(u,v);
            }
            u=(u%m+m)%m;
            require(c*u%m==1,"inverse");
            row[c]={m,u,data[m].data()};
        }
    }
    int64_t integral(int a,int q) const {
        // After the first step only the residue of each denominator matters.
        int x=q, y=a, previous=0, last=1;
        int64_t sum=0;
        while (y) {
            int b=previous ? 2*((std::abs(x)+std::abs(y))/(2*std::abs(y)))
                           : 2*(x/(2*y))+1;
            if ((x<0)!=(y<0)) b=-b;
            int next=int((int64_t(b)*last+previous)%N);
            if (next<0) next+=N;
            auto r=row[next];
            sum+=r.entry[r.inv*last%r.modulus];
            int z=x-b*y;
            require(std::abs(z)<std::abs(y),"division");
            previous=last;last=next;x=y;y=z;
        }
        require(std::abs(x)==1 && (last==q%N || last==N-q%N),"path");
        return sum;
    }
};
bool test(int p,int q,int g,int a_q,const Periods& form) {
    std::vector<int64_t> coeff(p);
    int a=1;
    for (int j=0;j<(q-1)/2;++j) {
        int r=a>q/2 ? q-a : a;
        coeff[j%p]+=2*form.integral(r,q);
        a=int64_t(a)*g%q;
    }
    require(a==q-1,"opposites");
    int64_t mass=0, linear=0, quadratic=0;
    for (int j=0;j<p;++j) {
        int64_t x=coeff[j]%p;
        mass+=coeff[j];
        linear=(linear+j*x)%p;
        quadratic=(quadratic+int64_t(j)*(j-1)/2*x)%p;
    }
    require(mass==0,"Hecke mass");
    require(linear==0,"linear coefficient");
    if (quadratic==0) return false;
    std::cout<<p<<','<<q<<','<<g<<','<<a_q<<','<<(quadratic+p)%p<<'\n';
    return true;
}
}
int main(int argc,char** argv) try {
    require(argc==2 || argc==3,"provide upper bound, or lower and upper bounds");
    const int first=argc==2 ? 3 : number(argv[1]);
    const int last=number(argv[argc-1]);
    require(first<=last,"empty interval");
    Periods form;
    int count=0, missed=0;
    std::cout<<"p,q,g,trace,quadratic\n";
    for (int p=first;p<=last;++p) if (prime(p)) {
        bool ok=false;
        for (int q=2*p+1, attempts=0;q<=max_q && attempts<64;q+=2*p) {
            if (N%q==0 || !prime(q)) continue;
            int t=trace(q);
            if ((q+1-t)%p==0) continue;
            ++attempts;
            if (test(p,q,generator(q),t,form)) { ok=true;break; }
        }
        if (ok) ++count;
        else { ++missed;std::cerr<<"missing "<<p<<'\n'; }
    }
    require(count+missed>0,"no odd primes");
    std::cerr<<"successful "<<count<<", missing "<<missed<<'\n';
    return missed ? 2 : 0;
} catch (const std::exception& e) {
    std::cerr<<e.what()<<'\n';
    return 1;
}

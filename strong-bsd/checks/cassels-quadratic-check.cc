// Finite two-matrix restriction-of-scalars model and random-form counts
// for cassels-quadratic.md. No arithmetic input tested.
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <random>
#include <stdexcept>
using namespace std;
using Count=uint64_t;
using Matrix=array<array<int,8>,8>;
void check(bool ok) { if(!ok) throw runtime_error("identity failed"); }
struct Layer {
    unsigned space=0;
    array<unsigned,16> error{};
    Count count=0;
};
Layer inspect(const Matrix& a,int m,int k) {
    Layer layer{};
    int n=1<<k;
    for(int v=0;v<(1<<(k*m));++v) {
        unsigned x=0,z=0;
        bool kernel=true;
        for(int i=0;i<m;++i) {
            x|=((v>>(i*k))&1)<<i;
            int y=0;
            for(int j=0;j<m;++j) y+=a[i][j]*((v>>(j*k))%n);
            if(y%n) { kernel=false; break; }
            z|=((y/n)&1)<<i;
        }
        if(!kernel) continue;
        ++layer.count;
        if(m<=4 && k>0) {
            layer.space|=1u<<x;
            layer.error[x]=z;
        }
    }
    return layer;
}

void transfer() {
    mt19937 gen(66331);
    int tests=0;
    for(int m=1;m<=4;++m) for(int k=1;k<=4;++k) {
        if(k*m>10) continue;
        for(int t=0;t<(k*m>7?24:180);++t) {
            Matrix a{},b{},c{};
            for(auto* p:{&a,&b}) for(int i=0;i<m;++i) for(int j=0;j<i;++j)
                (*p)[i][j]=-((*p)[j][i]=(2u*(gen()%32)));
            // Integral matrix on the regular C2 representation with specified
            // specializations a and b. Exhaustively count its kernel.
            for(int i=0;i<m;++i) for(int j=0;j<m;++j) {
                c[i][j]=c[i+m][j+m]=(a[i][j]+b[i][j])/2;
                c[i+m][j]=c[i][j+m]=(a[i][j]-b[i][j])/2;
            }
            auto p=inspect(a,m,k),q=inspect(b,m,k);
            unsigned intersection=p.space&q.space;
            unsigned radical=0;
            for(unsigned u=intersection;u;u&=u-1) {
                int x=countr_zero(u);
                bool in=true;
                for(unsigned v=intersection;v;v&=v-1) {
                    int y=countr_zero(v);
                    if(popcount((p.error[x]^q.error[x])&unsigned(y))&1) in=false;
                }
                radical+=in;
            }
            Count expected=inspect(a,m,k-1).count*inspect(b,m,k-1).count
                            *popcount(intersection)*radical;
            check(expected==inspect(c,2*m,k).count);
            ++tests;
        }
    }
    cout<<"quadratic kernel counts "<<tests<<"\n";
}

void means() {
    // Every binary subspace via reduced row echelon representatives, and
    // every alternating form. Group by dimension of the moving space.
    int tests=0;
    Count samples=0;
    for(int m=1;m<=5;++m) for(int fixed=0;fixed<=m;++fixed) {
        Count sums[6]={},counts[6]={};
        for(int piv=0;piv<(1<<m);++piv) {
            int v=popcount(unsigned(piv)), free=0;
            for(int p=0;p<m;++p) if(piv>>p&1)
                for(int j=p+1;j<m;++j) if(!(piv>>j&1)) ++free;
            for(int mask=0;mask<(1<<free);++mask) {
                int row[5]={},r=0,l=0;
                for(int p=0;p<m;++p) if(piv>>p&1) {
                    row[r]=1<<p;
                    for(int j=p+1;j<m;++j) if(!(piv>>j&1))
                        row[r]|=((mask>>(l++))&1)<<j;
                    ++r;
                }
                unsigned sub=0;
                for(int x=0;x<(1<<v);++x) {
                    int value=0;
                    for(int i=0;i<v;++i) if(x>>i&1) value^=row[i];
                    if((value>>fixed)==0) sub|=1u<<x;
                }
                for(int code=0;code<(1<<(v*(v-1)/2));++code) {
                    unsigned a[5]={};
                    int slot=0;
                    for(int i=0;i<v;++i) for(int j=0;j<i;++j)
                        if(code>>(slot++)&1) {a[i]|=1u<<j; a[j]|=1u<<i;}
                    Count radical=0;
                    for(unsigned u=sub;u;u&=u-1) {
                        unsigned image=0;
                        int x=countr_zero(u);
                        for(int i=0;i<v;++i) if(x>>i&1) image^=a[i];
                        bool in=true;
                        for(unsigned y=sub;y;y&=y-1)
                            if(popcount(image&unsigned(countr_zero(y)))&1) in=false;
                        radical+=in;
                    }
                    sums[v]+=popcount(sub)*radical;
                    ++counts[v];
                    ++samples;
                }
            }
        }
        for(int v=0;v<=m;++v) {
            int denominator=(1<<m)-1;
            check(counts[v]>0);
            check(sums[v]*denominator==counts[v]*
                  (denominator+3*((1<<fixed)-1)*((1<<v)-1)));
            ++tests;
        }
    }
    cout<<"means "<<tests<<", samples "<<samples<<"\n";
}
int main() { transfer(); means(); }

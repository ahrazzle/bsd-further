// Exact checks of the finite differences and successive kernel images in
// cassels-uniform.md and cassels-density.md.
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <map>
#include <random>
#include <stdexcept>
#include <vector>
using namespace std;
using Count=uint64_t;
void check(bool ok) { if(!ok) throw runtime_error("identity failed"); }

// Check the k-fold additive differences on two disjoint top blocks.
// Lower coefficients include contributions from an arbitrary extra twist.
void differences() {
    mt19937 gen(232311);
    int tests=0;
    for(int k=1;k<=5;++k) {
        const unsigned mod=1u<<k, size=mod*mod;
        for(int trial=0;trial<16;++trial) {
            vector<unsigned> values(size);
            values[0]=gen()%mod;
            for(unsigned mask=1;mask<size;++mask) {
                int d=popcount(mask);
                if(d<k) values[mask]=(gen()<<d)%mod;
                if(mask==mod-1 || mask==size-mod) values[mask]=mod/2;
            }
            for(unsigned bit=1;bit<size;bit<<=1)
                for(unsigned m=0;m<size;++m)
                    if(m&bit) values[m]=(values[m]+values[m^bit])%mod;
            for(int rep=0;rep<250;++rep) {
                unsigned w=gen()%size;
                vector<unsigned> h(k);
                for(auto& row:h) row=gen()%size;
                unsigned diff=0;
                for(unsigned mask=0;mask<mod;++mask) {
                    unsigned v=w;
                    for(int i=0;i<k;++i) if(mask>>i&1) v^=h[i];
                    if((k-popcount(mask))&1) diff-=values[v];
                    else diff+=values[v];
                }
                unsigned expected=0;
                for(int offset:{0,k}) {
                    bool kernel=false;
                    for(unsigned x=1;x<mod;++x) {
                        unsigned image=0;
                        for(unsigned row:h) image|=popcount((row>>offset)&x)&1;
                        if(!image) kernel=true;
                    }
                    if(!kernel) expected^=mod/2;
                }
                check(diff%mod==expected);
                ++tests;
            }
        }
    }
    cout<<"additive differences "<<tests<<"\n";
}

Count transitions(int m,int j) {
    if(j>m || (m-j)%2) return 0;
    Count num=1,den=1;
    for(int i=0;i<j;++i) {
        num*=(1u<<m)-(1u<<i);
        den*=(1u<<j)-(1u<<i);
    }
    Count nonsingular=Count(1)<<((m-j)*(m-j-1)/2);
    for(int i=1;i<=(m-j)/2;++i) {
        Count power=Count(1)<<(2*i-1);
        nonsingular=nonsingular/power*(power-1);
    }
    return num/den*nonsingular;
}

// Enumerate every alternating matrix A modulo 2^b for each listed size.
// At precision i+1 the image modulo 2 of ker(2A) is computed from A modulo 2^i.
void paths(int m,int b) {
    const int entries=m*(m-1)/2;
    const unsigned mod=1u<<b;
    const Count total=Count(1)<<(b*entries);
    map<vector<int>,Count> counts;
    for(Count number=0;number<total;++number) {
        unsigned a[4][4]={};
        Count code=number;
        for(int i=0;i<m;++i) for(int j=0;j<i;++j) {
            a[i][j]=code%mod;
            a[j][i]=mod-a[i][j];
            code/=mod;
        }
        array<unsigned,5> image{};
        for(unsigned v=0;v<(1u<<(m*b));++v) {
            unsigned red=0, obstruction=0;
            for(int i=0;i<m;++i) {
                red|=((v>>(i*b))&1)<<i;
                unsigned y=0;
                for(int j=0;j<m;++j) y+=a[i][j]*((v>>(j*b))%mod);
                obstruction|=y;
            }
            for(int k=1;k<=b;++k)
                if(obstruction%(1u<<k)==0) image[k]|=1u<<red;
        }
        vector<int> seq;
        for(int k=1;k<=b;++k) {
            unsigned count=popcount(image[k]);
            check(has_single_bit(count));
            seq.push_back(countr_zero(count));
        }
        ++counts[seq];
    }
    Count predicted=0;
    for(const auto& [seq,count]:counts) {
        Count expected=1;
        int n=m;
        for(int j:seq) {
            expected*=transitions(n,j)<<(entries-n*(n-1)/2);
            n=j;
        }
        check(count==expected);
        predicted+=expected;
    }
    check(predicted==total);
    cout<<"m="<<m<<" b="<<b<<" matrices "<<total<<" paths "<<counts.size()<<"\n";
}
int main() {
    differences();
    paths(2,4);
    paths(3,3);
    paths(4,2);
}

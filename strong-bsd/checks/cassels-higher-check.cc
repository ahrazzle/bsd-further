// Finite algebra tests for the higher pairing, matrix and recovery notes.
// No prime searches, L-values or Galois constructions are tested.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <random>
#include <stdexcept>
#include <vector>
using namespace std;
using Mask=uint64_t;
mt19937_64 rng(0x214a);
void check(bool ok) { if(!ok) throw runtime_error("finite test failed"); }

// Enumerate all kernel lifts for alternating four-by-four matrices mod 16.
// Verify the pairing is independent of the chosen lift and detects the next layer.
void layers() {
    int checks=0;
    for (int trial=0;trial<96;++trial) {
        int a[4][4]={};
        for(int i=0;i<4;++i) for(int j=0;j<i;++j)
            a[i][j]=-(a[j][i]=int(rng()%8) * (2<<(trial%3)));
        unsigned lift[5][16]={};
        for(int u=0;u<65536;++u) {
            int x=0, image[4]={};
            for(int j=0;j<4;++j) {
                int v=(u>>(4*j))&15;
                x|=(v&1)<<j;
                for(int i=0;i<4;++i) image[i]+=a[i][j]*v;
            }
            for(int k=1;k<=4;++k) {
                int error=0;
                bool in_kernel=true;
                for(int i=0;i<4;++i) {
                    if (image[i]%(1<<k)) in_kernel=false;
                    error|=((image[i]/(1<<k))&1)<<i;
                }
                if(!in_kernel) break;
                lift[k][x]|=1u<<error;
            }
        }
        for(int k=1;k<=3;++k) for(int x=0;x<16;++x) if (lift[k][x]) {
            bool radical=true;
            for(int y=0;y<16;++y) if (lift[k][y]) {
                int value=-1;
                for(int z=0;z<16;++z) if(lift[k][x]>>z&1) {
                    int bit=popcount(unsigned(z&y))&1;
                    check(value<0 || bit==value);
                    check(x!=y || !bit);
                    value=bit;
                }
                if(value) radical=false;
                ++checks;
            }
            check(radical==bool(lift[k+1][x]));
        }
    }
    cout<<"lift-pair comparisons "<<checks<<"\n";
}

// The rank oracle is independent of the matching expansion.
using Poly=vector<Mask>;
using Matrix=array<array<Poly,7>,7>;
int unit(const Matrix& b, unsigned vertices, Mask w) {
    unsigned rows[7]={};
    for(unsigned p=vertices;p;p&=p-1) {
        int i=countr_zero(p);
        for(unsigned q=p&(p-1);q;q&=q-1) {
            int j=countr_zero(q);
            for(Mask term:b[i][j]) if((term&w)==term) {
                rows[i]^=1u<<j;
                rows[j]^=1u<<i;
            }
        }
    }
    unsigned pivots[7]={};
    for(unsigned p=vertices;p;p&=p-1) {
        unsigned row=rows[countr_zero(p)];
        while(row && pivots[countr_zero(row)]) row^=pivots[countr_zero(row)];
        if(!row) return 0;
        pivots[countr_zero(row)]=row;
    }
    return 1;
}
int interpolate(int t,int k) {
    int n=1+k*k*t*(t-1)/2;
    check(n<64 && t<=7 && k<=3);
    Matrix actual,known,blocks;
    int used=0, checks=0;
    vector<Poly> monomials(k);
    monomials[0].push_back(0);
    for(int d=1;d<k;++d) for(Mask s:monomials[d-1])
        for(int l=bit_width(s);l<n;++l) monomials[d].push_back(s|(Mask(1)<<l));
    for(int i=0;i<t;++i) for(int j=i+1;j<t;++j) {
        for(int l=0;l<k;++l) {
            Mask block=((Mask(1)<<k)-1)<<used;
            used+=k;
            blocks[i][j].push_back(block);
        }
        actual[i][j]=known[i][j]=blocks[i][j];
        for(auto& level:monomials) for(Mask s:level)
            if((rng()&7u)<(k==3?1u:4u)) actual[i][j].push_back(s);
    }
    Mask face=(Mask(1)<<(k*(t/2)+1))-1;
    int missing[8]={};
    for(int omit=0;omit<(t%2?3:1);++omit) {
        unsigned vertices=((1u<<t)-1)^(t%2?1u<<omit:0);
        for(Mask z=face;z;z=(z-1)&face) missing[omit]^=unit(actual,vertices,z);
        check(missing[omit]==unit(actual,vertices,0));
    }
    for(int d=k-1;d>=0;--d) {
        Matrix next=known;
        for(int i=0;i<t;++i) for(int j=i+1;j<t;++j) {
            int omit=0;
            if(t%2) while(omit==i || omit==j) ++omit;
            unsigned vertices=((1u<<t)-1)^(t%2?1u<<omit:0);
            for(Mask s:monomials[d]) {
                Mask w=s;
                unsigned rem=vertices^(1u<<i)^(1u<<j);
                while(rem) {
                    int a=countr_zero(rem);
                    rem&=rem-1;
                    int b=countr_zero(rem);
                    rem&=rem-1;
                    for(Mask block:blocks[a][b]) if(!(block&s)) {
                        w|=block;
                        break;
                    }
                }
                check(popcount(w)==k*(t/2-1)+d);
                int coeff=missing[omit]^unit(known,vertices,0);
                for(Mask z=w;z;z=(z-1)&w)
                    coeff^=unit(actual,vertices,z)^unit(known,vertices,z);
                if(coeff) next[i][j].push_back(s);
                ++checks;
            }
        }
        known=next;
    }
    for(int i=0;i<t;++i) for(int j=i+1;j<t;++j) {
        for(auto* v:{&actual[i][j],&known[i][j]}) sort(v->begin(),v->end());
        check(actual[i][j]==known[i][j]);
    }
    return checks;
}

// Each prescribed vector occurs an odd number of times on the allocated cube,
// even with arbitrary lower terms and a spare variable fixed to one.
void selection() {
    int checks=0;
    for(int trial=0;trial<64;++trial) {
        array<Poly,5> conditions;
        int used=0;
        for(int i=0;i<5;++i) {
            int degree=1+i%3;
            conditions[i].push_back(((1u<<degree)-1)<<used);
            used+=degree;
            for(unsigned s=0;s<1024;++s)
                if(popcount(s)<degree && (rng()&1)) conditions[i].push_back(s);
        }
        check(used==9);
        bool odd[32]={};
        for(unsigned z=512;z<1024;++z) {
            unsigned value=0;
            for(int i=0;i<5;++i) for(Mask s:conditions[i])
                if((s&z)==s) value^=1u<<i;
            odd[value]=!odd[value];
        }
        for(bool parity:odd) {
            check(parity);
            ++checks;
        }
    }
    cout<<"selection parities "<<checks<<"\n";
}
int main() {
    layers();
    selection();
    int recovered=0;
    for(int t=2;t<=7;++t) for(int k=1;k<=3;++k) {
        if(1+k*k*t*(t-1)/2>=64) continue;
        for(int trial=0;trial<(k==3?2:12);++trial) recovered+=interpolate(t,k);
    }
    cout<<"matrix coefficients recovered "<<recovered<<"\n";
}

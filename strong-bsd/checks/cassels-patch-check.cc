// Finite models for cassels-patch.md.
// No elliptic curve or global Galois field is constructed here.
#include <array>
#include <bit>
#include <iostream>
#include <map>
#include <random>
#include <stdexcept>
#include <vector>
using namespace std;
void check(bool ok) { if(!ok) throw runtime_error("identity failed"); }

struct Frobenius {
    int a,b,c,d;
    Frobenius square() const {
        return {a*a+b*c, b*(a+d),c*(a+d),d*d+b*c};
    }
    int act(int x) const {
        return ((a*(x&1)+b*(x>>1))&1)+2*((c*(x&1)+d*(x>>1))&1);
    }
    // Additive ramified twist with inertia -1 on the 2-adic Tate module.
    // Inputs x,y are cocycle evaluations on Frobenius and tame inertia at level 2.
    // The torsion point of Kummer origin has residue y. A fourth-torsion half
    // gives x=(F-1)y/2 modulo the image of F-1 on the residual plane.
    bool kummer(int x,int y) const {
        if(act(y)!=y) return false;
        int u=((a-1)*(y&1)+b*(y>>1))/2;
        int v=(c*(y&1)+(d-1)*(y>>1))/2;
        int adjust=x^(u&1)^(2*(v&1));
        for(int t=0;t<4;++t) if((act(t)^t)==adjust) return true;
        return false;
    }
};

void local_check() {
    int counts[3]={};
    for(int i=0;i<256;++i) {
        Frobenius f{i%4,(i/4)%4,(i/16)%4,i/64};
        if((f.a*f.d-f.b*f.c)%2==0) continue;
        auto ff=f.square();
        if(ff.act(1)!=1 || ff.act(2)!=2) continue;
        int e=(f.act(1)==1 && f.act(2)==2)?2:1;
        Frobenius twist{-f.a,-f.b,-f.c,-f.d};
        int extra=0;
        for(int x=0;x<4;++x) for(int y=0;y<4;++y) if(f.act(y)==y) {
            bool old=f.kummer(x,y);
            bool over_extension=ff.kummer(x^f.act(x),y);
            check(!old || over_extension);
            if(over_extension!=old) ++extra;
            if(e==1) check(old==twist.kummer(x,y));
        }
        check(extra==(e==1?0:12));
        ++counts[e];
    }
    cout<<"local models: transposition "<<counts[1]<<", identity "<<counts[2]<<"\n";
}

// Model the separate characters, allowing linear dependencies among membership
// bits and the unramified signs. Test every Fourier coefficient of each part.
void patch_check() {
    mt19937 gen(341122);
    int parts=0,sharp=0,coefficients=0;
    for(int trial=0;trial<500;++trial) {
        int n=1+gen()%7, size=1<<n;
        vector<int> e(n+1),support(n+1),sign(n+1),trace(n+1);
        for(int p=0;p<=n;++p) {
            e[p]=gen()%3;
            support[p]=gen()%size;
            sign[p]=gen()%size;
            trace[p]=int(gen()%17)*2-16+(e[p]==0);
        }
        auto bit=[](int x,int a) {return popcount(unsigned(x&a))%2;};
        map<int,vector<int>> cells;
        for(int x=0;x<size;++x) {
            int id=0;
            for(int p=0;p<=n;++p) if(e[p] && bit(x,support[p])) {
                id|=1<<(2*p);
                if(e[p]==2 && bit(x,sign[p])) id|=2<<(2*p);
            }
            cells[id].push_back(x);
        }
        for(auto& [id,cell]:cells) {
            check(has_single_bit(cell.size()));
            int codim=n-countr_zero(cell.size()), label=gen()%size;
            vector<long long> terms;
            int paid=0;
            for(int x:cell) {
                int cost=0;
                long long w=bit(x,label)?-1:1;
                for(int p=0;p<=n;++p) {
                    bool in=bit(x,support[p]);
                    int chi=bit(x,sign[p])?-1:1;
                    w*=in ? (1<<e[p]) : trace[p]-2*chi;
                    cost+=in ? e[p] : int(e[p]>0);
                }
                check(cost>=codim);
                paid=cost;
                terms.push_back(w);
            }
            sharp+=paid==codim;
            ++parts;
            for(int h=0;h<size;++h) {
                long long sum=0;
                for(size_t i=0;i<cell.size();++i)
                    sum+=bit(h,cell[i])?-terms[i]:terms[i];
                check(sum%size==0);
                ++coefficients;
            }
        }
    }
    cout<<"parts "<<parts<<", exact cost "<<sharp<<", integral coefficients "<<coefficients<<"\n";
}
int main() {
    local_check();
    patch_check();
}

// g++ -std=c++17 -O3 -Wall -Wextra dyadic-reach.cc -o dyadic-reach
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
#ifdef NDEBUG
#error Assertions required
#endif

using Bits = __uint128_t;
constexpr int N=389, M=16, P=96;
constexpr Bits ALL=(Bits(1)<<P)-1;
using Lines=std::array<Bits,N+1>;
using Vectors=std::array<std::array<int,M>,M>;
Vectors idx;
std::array<int,N> inv;

void coordinates() {
    for(auto& row:idx) row.fill(-1);
    int n=0;
    for(int x=0;x<M;x++) for(int y=0;y<M;y++)
        if(((x|y)&1) && idx[x][y]<0)
            idx[x][y]=idx[(M-x)%M][(M-y)%M]=n++;
    assert(n==P);
    for(int x=1;x<N;x++) {
        int t=1;
        while(t*x%N!=1) t++;
        inv[x]=t;
    }
}

struct Arrow {
    int j;
    std::array<int,N+1> perm;
    std::array<std::array<Bits,256>,12> blocks;
    Arrow(int n,int degree) {
        int a,b,c,d,e,f,h,k;
        std::cin>>j>>a>>b>>c>>d>>e>>f>>h>>k;
        assert(std::cin && 0<=j && j<n);
        for(int v:{a,b,c,d}) assert(0<=v && v<N);
        for(int v:{e,f,h,k}) assert(0<=v && v<M);
        assert((a*d-b*c)%N!=0 && (e*k-f*h-degree)%M==0);
        std::array<int,N+1> counts{};
        for(int z=0;z<=N;z++) {
            int x=z==N?1:z, y=z==N?0:1;
            int v=(c*x+d*y)%N;
            perm[z]=v==0?N:(a*x+b*y)*inv[v]%N;
            assert(++counts[perm[z]]==1);
        }
        std::array<Bits,P> bits{};
        for(int x=0;x<M;x++) for(int y=0;y<M;y++) {
            if(idx[x][y]<0) continue;
            int t=idx[(e*x+f*y)%M][(h*x+k*y)%M];
            bits[idx[x][y]]=t<0?0:Bits(1)<<t;
        }
        int killed=std::count(bits.begin(),bits.end(),Bits(0));
        assert(killed==(degree==1?0:32));
        for(int t=0;t<12;t++) {
            blocks[t][0]=0;
            for(unsigned m=1;m<256;m++)
                blocks[t][m]=blocks[t][m&(m-1)]|bits[8*t+__builtin_ctz(m)];
        }
    }
    void apply(const Lines& from, Lines& to) const {
        for(int z=0;z<=N;z++) {
            Bits w=from[z];
            if(!w) continue;
            Bits v=0;
            for(int t=0;t<12;t++,w>>=8) v|=blocks[t][unsigned(w)&255];
            to[perm[z]]|=v;
        }
    }
};

int main() {
    coordinates();
    int n;
    std::cin>>n;
    assert(std::cin && 0<n && n<1000);
    std::vector<Arrow> arrows;
    arrows.reserve(3*n);
    std::vector<Arrow> units;
    for(int i=0;i<n;i++) {
        for(int t=0;t<3;t++) arrows.emplace_back(n,2);
        int m;
        std::cin>>m;
        assert(std::cin && 1<=m && m<=3);
        for(int t=0;t<m;t++) {
            Arrow a(n,1);
            assert(a.j==i);
            if(m>1) units.push_back(a);
        }
    }
    for(int run=0;run<2;run++) {
        int i,z,x,y;
        std::cin>>i>>z>>x>>y;
        assert(std::cin && 0<=i && i<n && 0<=z && z<=N);
        assert(0<=x && x<M && 0<=y && y<M && idx[x][y]>=0);
        std::vector<Lines> current(n, Lines{}), next(n, Lines{});
        current[i][z]=Bits(1)<<idx[x][y];
        for(int depth=4;;depth++) {
            for(auto& a:units) {
                Lines copy=current[a.j];
                a.apply(copy,current[a.j]);
            }
            if(std::all_of(current.begin(),current.end(),[](const Lines& a) {
                return std::all_of(a.begin(),a.end(),[](Bits v){return v==ALL;});
            })) {
                std::cout<<depth<<'\n';
                break;
            }
            assert(depth<53);
            std::fill(next.begin(), next.end(), Lines{});
            for(int j=0;j<n;j++) for(int t=0;t<3;t++) {
                const auto& a=arrows[3*j+t];
                a.apply(current[j],next[a.j]);
            }
            current.swap(next);
        }
    }
}

// Ordinary modular-symbol moments for N=19040, p=11.
// Run beside cassels-period-table.txt. See tame-ordinary.md.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

namespace {
using word = std::uint64_t;
using wide = __uint128_t;
constexpr int p=11, N=19040, count=13824, max_t=18, ap=-4;
using Row=std::array<word,max_t>;
using Block=std::array<Row,max_t>;
std::array<word,max_t+1> pp;
word mod, inv_alpha;
int T;
void check(bool b,const char* s) {
    if (!b) throw std::runtime_error(s);
}
int red(int a,int q) {a%=q;return a<0?a+q:a;}
word least(int a) {
    const auto m=std::int64_t(mod);
    auto z=std::int64_t(a)%m;
    return word(z<0?z+m:z);
}
word mul(word a,word b) {return wide(a)*b%mod;}
word inverse(word a) {
    check(a%p,"nonunit");
    word v=1;
    for (int i=1;i<p;++i) if (a%p*i%p==1) v=i;
    for (int j=1;j<T;j*=2) v=mul(v,(mod+2-mul(v,a))%mod);
    check(mul(v,a)==1,"inverse");
    return v;
}
void initialize(int t) {
    check(t>=3 && t<=max_t,"working exponent must lie in [3,18]");
    T=t;
    pp[0]=1;
    for (int i=1;i<=T;++i) pp[i]=p*pp[i-1];
    mod=pp[T];
    word alpha=least(ap);
    for(int j=1;j<T;++j) alpha=(mod+least(ap)-mul(p,inverse(alpha)))%mod;
    inv_alpha=inverse(alpha);
    check((mul(alpha,alpha)+p+mod-mul(least(ap),alpha))%mod==0,"ordinary root");
}

struct Mat {
    int a,b,c,d;
    Mat adj()const {return {d,-b,-c,a};}
    int det()const {return a*d-b*c;}
    Mat operator*(Mat v)const {
        return {a*v.a+b*v.c,a*v.b+b*v.d,c*v.a+d*v.c,c*v.b+d*v.d};
    }
};
Mat chart(int b) {
    if (b==p) return {1,0,0,1};
    return {0,-1,1,-b};
}
Mat branch(int b) {
    if (b==p) return {0,-1,p,0};
    return {1,-(b%2?b-p:b),0,p};
}
int excluded(Mat v) {
    for (int x=0;x<p;++x) if ((v.c*x+v.d)%p==0) return x;
    check(v.c%p==0 && v.d%p,"excluded ball");
    return p;
}

// Decompose [infinity]-[x/y] using only even partial quotients, or
// [x/y]-[0] using odd denominators. Each returned edge is [left]-[right].
std::vector<Mat> path(int x,int y,bool odd) {
    std::vector<Mat> out;
    int a=1,b=0,c=0,d=1;
    if (!odd) out.push_back({1,0,0,1});
    int u=y,v=x;
    bool first=true;
    while(v) {
        int q=odd && first?2*(std::abs(u)/(2*std::abs(v)))+1:
                            2*((std::abs(u)+std::abs(v))/(2*std::abs(v)));
        if((u<0)!=(v<0)) q=-q;
        int r=u-q*v;
        check(std::abs(r)<std::abs(v),"continued fraction");
        u=v;v=r;
        int h=a+q*b,k=c+q*d;
        Mat z=odd?Mat{h,b,k,d}:Mat{b,h,d,k};
        if(z.det()<0) {z.a=-z.a;z.c=-z.c;}
        check(z.det()==1,"edge");
        if(odd) check(z.c%2 && z.d%2,"odd denominators");
        else check((z.a+z.c)%2 && (z.b+z.d)%2,"alternating parity");
        out.push_back(z);
        a=b;b=h;c=d;d=k;first=false;
    }
    check(b*y==d*x,"endpoint");
    return out;
}

// Index the projective bottom rows, with both entries odd, by local charts.
struct Table {
    int inv[33][33]{};
    std::array<int,count> c{},d{},phi{};
    int index(int u,int v)const {
        check(u%2 && v%2,"even denominator");
        int z=(red(v,32)*inv[32][red(u,32)]%32)/2;
        for(int q:{5,7,17}) {
            int x=red(u,q),y=red(v,q);
            check(x || y,"nonprimitive row");
            z=z*(q+1)+(x?y*inv[q][x]%q:q);
        }
        return z;
    }
    Table() {
        for(int q:{32,5,7,17}) for(int i=1;i<q;++i)
            for(int j=1;j<q;++j) if(i*j%q==1) inv[q][i]=j;
        std::ifstream f("cassels-period-table.txt");
        int x,y,z,n=0;
        while(f>>x>>y>>z) {
            check(x>0 && x<N && y>0 && y<N && std::abs(z)<100,"table row");
            int i=index(x,y);
            check(!c[i],"duplicate row");
            c[i]=x;d[i]=y;phi[i]=z;++n;
        }
        check(f.eof() && n==count,"period count");
    }
    int shift(int i,Mat v)const {
        return index(c[i]*v.a+d[i]*v.c,c[i]*v.b+d[i]*v.d);
    }
};

// Coefficients of powers of the fractional linear substitution, at zero.
Block powers(Mat h) {
    check(h.c%p==0 && h.d%p!=0,"chart");
    Block z{};
    word t=inverse(least(h.d));
    word a=mul(least(h.a),t),b=mul(least(h.b),t),c=mul(least(-h.c),t);
    z[0][0]=1;
    for(int j=1;j<T;++j) {
        z[j][0]=mul(b,z[j-1][0]);
        for(int k=1;k<T;++k)
            z[j][k]=(mul(b,z[j-1][k])+mul(a,z[j-1][k-1])+mul(c,z[j][k-1]))%mod;
    }
    return z;
}

// All matrices and branch paths are independent of the level-N bottom row.
// The address stores the transformed bottom row and the new excluded ball.
struct Piece {
    int b,missing;
    Mat L;
    std::vector<int> addr;
};
struct PathTerm {
    int piece;
    Block coeff;
};
using Transitions=std::array<std::vector<PathTerm>,p+1>;
using Moments=std::vector<Row>;
int pos(int i,int b) {return b*count+i;}

struct Lift {
    Table table;
    std::vector<Piece> pieces;
    Transitions maps;
    Moments m;
    explicit Lift():m((p+1)*count) {
        std::vector<int> local(m.size());
        for(int b=0;b<=p;++b) {
            Mat A=branch(b);
            auto steps=b==p?std::vector<Mat>{{0,-1,1,0}}:path(A.b,p,false);
            for(Mat L:steps) {
                int e=excluded(L);
                Mat change=A.adj()*L;
                Piece s{b,e,L,std::vector<int>(count)};
                for(int i=0;i<count;++i) {
                    int j=table.shift(i,change);
                    s.addr[i]=pos(j,e);
                    local[pos(i,b)]+=table.phi[j];
                }
                pieces.push_back(std::move(s));
            }
        }
        check(pieces.size()*(max_t-1)<=1000,"accumulator bound");
        for(int c=0;c<=p;++c) for(int i=0;i<int(pieces.size());++i) {
            const auto& s=pieces[i];
            if (c==s.b) continue;
            Mat h=chart(c)*branch(s.b).adj()*s.L*chart(s.missing).adj();
            check(h.det()==p && h.a%p==0,"contracting map");
            auto z=powers(h);
            for(int j=0;j<T;++j) for(int k=0;k<T;++k)
                check(z[j][k]%pp[k]==0,"filtration");
            maps[c].push_back({i,z});
        }
        for(int i=0;i<count;++i) {
            int sum=0;
            for(int c=0;c<=p;++c) {
                int j=pos(i,c);
                sum+=local[j];
                m[j][0]=(mod+least(table.phi[i])-mul(inv_alpha,least(local[j])))%mod;
            }
            check(sum==ap*table.phi[i],"Hecke relation");
        }
        for(int c=0;c<=p;++c) for(int i=0;i<count;++i) {
            word total=0;
            for(const PathTerm& l:maps[c])
                total=(total+m[pieces[l.piece].addr[i]][0])%mod;
            check(m[pos(i,c)][0]==mul(inv_alpha,total),"degree-zero compatibility");
        }
        std::cerr<<count<<" Hecke rows, "<<m.size()<<" masses, "<<pieces.size()
                 <<" path terms, alpha="<<inverse(inv_alpha)<<" mod "<<mod<<"\n";
    }

    template<class Acc>
    void step(int r,Moments& next)const {
        // At most 1000 products of residues below 11^r per accumulator.
        word modulus=pp[r];
        for(int c=0;c<=p;++c) {
            auto block=maps[c];
            for(auto& l:block) for(auto& row:l.coeff) for(word& x:row) x%=modulus;
            for(int i=0;i<count;++i) {
                std::array<Acc,max_t> total{};
                for(const auto& l:block) {
                    const Row& source=m[pieces[l.piece].addr[i]];
                    for(int j=1;j<=T-r;++j) {
                        const Row& u=l.coeff[j];
                        Acc a=Acc(u[0])*(source[0]%modulus);
                        for(int k=1;k<r;++k) a+=Acc(u[k])*source[k];
                        total[j]+=a;
                    }
                }
                const auto index=pos(i,c);
                for(int j=1;j<=T-r;++j) {
                    word value=mul(inv_alpha,total[j]%modulus)%modulus;
                    check(value%pp[r-1]==m[index][j],"lost a precision digit");
                    next[index][j]=value;
                }
            }
        }
    }
    void lift() {
        Moments next=m;
        for(int r=1;r<T;++r) {
            if(r<=7) step<word>(r,next);
            else step<wide>(r,next);
            // Preserve the moments that already reached their final precision.
            if(r>1) for(std::size_t i=0;i<m.size();++i) next[i][T-r+1]=m[i][T-r+1];
            m.swap(next);
            std::cerr<<"precision step "<<r<<"/"<<T-1<<"\n";
        }
    }
    Row path_moments(int b)const {
        Row answer{};
        for(auto L:path(-b,p,true)) {
            int e=excluded(L);
            const Row& v=m[pos(table.index(L.c,L.d),e)];
            auto z=powers(L*chart(e).adj());
            for(int j=0;j<T;++j) for(int k=0;k<T;++k) {
                check(z[j][k]%pp[std::max(k-j,0)]==0,"final precision");
                answer[j]=(answer[j]+mul(z[j][k],v[k]))%pp[T-j];
            }
        }
        return answer;
    }
};
}

int main(int argc,char** argv) try {
    check(argc==2,"usage: tame-ordinary precision");
    initialize(std::stoi(argv[1]));
    Lift driver;
    driver.lift();
    for(int b=1;b<p;++b) {
        std::cout<<b;
        auto answer=driver.path_moments(b);
        for(int j=0;j<T;++j) std::cout<<" "<<answer[j];
        std::cout<<"\n";
    }
    return 0;
} catch(const std::exception& e) {
    std::cerr<<e.what()<<"\n";
    return 1;
}

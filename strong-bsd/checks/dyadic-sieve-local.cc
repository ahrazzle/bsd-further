// Proof replay for the odd index of a rank-sixteen point lattice at 389.
// Compile with a C++20 compiler supporting 128-bit integers.
#include "dyadic-sieve-local.h"
#include <bit>
#include <charconv>
#include <cstdio>
#include <numeric>
#include <string>

namespace local389 {
constexpr U bound=3633047000, second_bound=42882;
constexpr int block=1000000;
struct Aff { U x,y,z; };

U add0(U a,U b) { return a+b>=p?a+b-p:a+b; }
U sub0(U a,U b) { return a>=b?a-b:a+p-b; }
U mul0(U a,U b) { return a*b%p; }
U sq0(U a) { return mul0(a,a); }

struct Curve {
    U c;
    Aff dbl(Aff a) const {
        if(!a.z||!a.y) return {0,1,0};
        U u=mul0(4,mul0(a.x,sq0(a.y)));
        U f=add0(mul0(3,sq0(a.x)),mul0(c,sq0(sq0(a.z))));
        U x=sub0(sq0(f),add0(u,u));
        U y=sub0(mul0(f,sub0(u,x)),mul0(8,sq0(sq0(a.y))));
        return {x,y,mul0(add0(a.y,a.y),a.z)};
    }
    Aff mixed(Aff a,Aff b) const {
        if(!a.z) return b;
        U z=sq0(a.z);
        U h=sub0(mul0(b.x,z),a.x);
        U f=sub0(mul0(b.y,mul0(z,a.z)),a.y);
        if(!h) return f?Aff{0,1,0}:dbl(a);
        U h2=sq0(h), h3=mul0(h,h2),u=mul0(a.x,h2);
        U x=sub0(sub0(sq0(f),h3),add0(u,u));
        return {x,sub0(mul0(f,sub0(u,x)),mul0(a.y,h3)),mul0(h,a.z)};
    }
    bool kills(U n,Aff a) const {
        Aff q=a;
        for(int i=int(std::bit_width(n))-2;i>=0;i--) {
            q=dbl(q);
            if((n>>i)&1) q=mixed(q,a);
        }
        return q.z==0;
    }
};

std::vector<int> primes;
void initialize() {
    std::vector<bool> composite(65536);
    for(int i=2;i<65536;i++) if(!composite[i]) {
        primes.push_back(i);
        for(int j=2*i;j<65536;j+=i) composite[j]=true;
    }
}
std::vector<U> factors(U n) {
    std::vector<U> res;
    for(U q:primes) {
        if(q*q>n) break;
        if(n%q==0) {
            res.push_back(q);
            do n/=q; while(n%q==0);
        }
    }
    if(n>1) res.push_back(n);
    return res;
}

bool certify(S a) {
    need(a>=-130000 && a<=130000 && U(a*a)<=4*p,"trace range");
    if(p<2000) return false;
    // An order >4 sqrt(p) singles out the claimed integer in the Hasse interval.
    U l=1;
    for(S j=0;j<64;j++) {
        U u=U(4*j*j*j+4*j*j-8*j+1)%p;
        if(!u) continue;
        U sign=power_mod(u,(p-1)/2);
        need(sign==1||sign==p-1,"character");
        U n=U(S(p)+1-(sign==1?a:-a));
        Curve curve{mul0(sub0(0,3024%p),sq0(u))};
        Aff v{mul0(U(36*j+12),u),mul0(108,sq0(u)),1};
        need(sq0(v.y)==add0(mul0(v.x,add0(sq0(v.x),curve.c)),
                          mul0(46224,mul0(u,sq0(u)))),"witness on twist");
        need(curve.kills(n,v),"invalid point count");
        auto qs=factors(n);
        U e=1;
        while(!qs.empty()) {
            U q=qs.back();qs.pop_back();
            U t=n;
            while(t%q==0 && curve.kills(t/q,v)) t/=q;
            while(t%q==0) {e*=q; t/=q;}
            if(e*e>16*p) return true;
        }
        // On either twist, e divides the error of the proposed trace.
        l=(l/std::gcd(l,e))*e;
        if(W(l)*l>16*p) return true;
    }
    return false;
}

void direct(S a) {
    need(p<2000000,"unresolved trace witness");
    std::vector<int> leg(p,-1);
    leg[0]=0;
    for(U i=1;i<=p/2;i++) leg[i*i%p]=1;
    S t=0;
    for(U i=0;i<p;i++)
        t-=leg[add0(mul0(i,sub0(mul0(i,4*i+4),8)),1)];
    need(t==a,"direct trace");
}

bool candidate(U n) {
    return n%64==1 || n%64==63 ||
        (n<second_bound && (n%64==31||n%64==33));
}
struct Record { U prime; S trace; int status=0; int rank=-1; bool small=false; };
void verify(Record& row) {
    setup(row.prime);
    if(!certify(row.trace)) {
        direct(row.trace);
        row.small=true;
    }
    if(p==127) { row.status=2; return; }
    row.rank=local_test(row.trace);
    if(row.rank<0) {
        row.status=1;
        row.rank=local_test(row.trace,true);
    }
}
U argument(const char *s) {
    U n=0;
    auto end=s+std::char_traits<char>::length(s);
    auto result=std::from_chars(s,end,n);
    need(result.ec==std::errc()&&result.ptr==end,"integer endpoint");
    return n;
}
struct Count {
    U all=0,direct=0,alternate=0,auxiliary=0,unresolved=0;
    void report(U lo,U hi) const {
        std::cout<<"range "<<lo<<" "<<hi<<" primes "<<all<<" direct "<<direct
                 <<" alternate "<<alternate<<" auxiliary "<<auxiliary
                 <<" unresolved "<<unresolved<<std::endl;
    }
};
int run(int argc,char** argv) {
    static_assert(std::endian::native==std::endian::little);
    need(argc==1 || argc==3,"usage: verify [start stop] < traces.bin");
    U lo=argc==3?argument(argv[1]):2, hi=argc==3?argument(argv[2]):bound;
    need(lo>=2 && lo<hi && hi<=bound,"range");
    initialize();
    Count count;
    for(U start=lo;start<hi;start+=block) {
        U stop=std::min(hi,start+block);
        std::vector<bool> composite(stop-start);
        for(U q:primes) {
            if(q*q>=stop) break;
            for(U j=std::max(q*q,((start+q-1)/q)*q);j<stop;j+=q)
                composite[j-start]=true;
        }
        std::vector<Record> jobs;
        for(U i=start;i<stop;i++) if(candidate(i)&&!composite[i-start]) {
            U q;
            std::int32_t a;
            need(std::fread(&q,sizeof(q),1,stdin)==1&&q==i,"missing or unordered prime");
            need(std::fread(&a,sizeof(a),1,stdin)==1,"missing trace");
            jobs.push_back({i,a});
        }
        #ifdef _OPENMP
        #pragma omp parallel for schedule(dynamic,8)
        #endif
        for(int k=0;k<int(jobs.size());k++) {
            auto& row=jobs[k];
            try {
                verify(row);
            } catch(const std::exception& e) {
                std::cerr<<"Error at "<<row.prime<<" "<<e.what()<<std::endl;
                std::abort();
            }
        }
        for(auto& row:jobs) {
            count.all++;
            count.direct+=row.small;
            count.alternate+=(row.status==1);
            if(row.status==2) count.auxiliary++;
            else if(row.rank!=16) {
                std::cout<<"UNRESOLVED "<<row.prime<<" "<<row.trace<<" "<<row.rank<<std::endl;
                count.unresolved++;
            }
        }
        if(stop==hi || ((stop-lo)/block)%10==0) count.report(lo,stop);
    }
    need(std::fgetc(stdin)==EOF && !std::ferror(stdin),"trailing input");
    std::cout<<"Verified trace supply and checked local ranks.\n";
    return count.unresolved?2:0;
}
} // namespace local389

int main(int argc,char** argv) try {
    return local389::run(argc,argv);
} catch(const std::exception& e) {
    std::cerr<<e.what()<<'\n';
    return 1;
}

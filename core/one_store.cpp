// Simulate from fair random packets. Never read a prediction or a preferred count interval.
#include <cstdint>
#include <cassert>
#include <algorithm>
#include <iostream>
#include <vector>
#include <string>
#include <array>
using U=uint32_t;
using L=uint64_t;
std::array<U,4> random_packet(L key,U domain,U trial,U block){
    U a=block,b=trial,c=domain,d=0x5E1F1053;
    U k=key,q=key>>32;
    for(int round=0;round<10;++round){
        const L x=L(0xD2511F53)*a,y=L(0xCD9E8D57)*c;
        a=U(y>>32)^b^k;b=U(y);c=U(x>>32)^d^q;d=U(x);
        k+=0x9E3779B9;q+=0xBB67AE85;
    }
    return {a,b,c,d};
}
struct Ledger {
    int stock,spilled=0,used=0;
    int count[4]{};
    unsigned bearings=0;
    explicit Ledger(int cap):stock(cap){}
    bool stroke(int cap,U incoming){
        const int use=incoming&1;
        if(use&&stock==0)return false;
        used+=use;
        stock+=1-2*use;
        if(stock>cap){++spilled;stock=cap;}
        const unsigned u=incoming>>1;
        const int a=u<4,b=u<unsigned(use?6:2),c=u<unsigned(use?7:1);
        // An event displaces a bearing and leaves its successor installed, changing orientation.
        const unsigned next=bearings^unsigned(a+2*b+4*c+8*use);
        const unsigned changed=next^bearings;
        for(int i=0;i<4;++i)count[i]+=(changed>>i)&1;
        bearings=next;
        return true;
    }
    void check(int cap,int t)const{
        assert(stock>=0&&stock<=cap&&stock+spilled+2*used==cap+t&&count[3]==used);
        for(int j=0;j<4;++j)assert((count[j]&1)==int((bearings>>j)&1));
    }
};
struct Observe {
    int t;
    std::vector<std::array<U,8>> counts;
    explicit Observe(int time):t(time),counts(time+1){}
    void add(const Ledger& p,int cap) {
        p.check(cap,t);
        for(int j=0;j<4;++j)++counts[p.count[j]][2*j+int(2*p.stock>=cap)];
    }
    void write()const{
        for(int k=0;k<=t;++k){
            const auto& a=counts[k];
            if(*std::max_element(a.begin(),a.end())==0)continue;
            std::cout<<"H,"<<t<<','<<k;
            for(U x:a)std::cout<<','<<x;
            std::cout<<'\n';
        }
    }
};
int main(int argc,char** argv){
    if(argc==2&&std::string(argv[1])=="exercise"){
        int cap;std::string text;
        while(std::cin>>cap>>text){
            Ledger d(cap);int t=0;
            for(char c:text){if(!d.stroke(cap,c-'A'))break;++t;}
            d.check(cap,t);
            std::cout<<t<<','<<d.stock<<','<<d.spilled;
            for(int j:d.count)std::cout<<','<<j;
            std::cout<<'\n';
        }
        return 0;
    }
    assert(argc>=8);
    L key=std::stoull(argv[1],nullptr,16);
    U domain=std::stoul(argv[2]),start=std::stoul(argv[3]),n=std::stoul(argv[4]);
    int cap=std::stoi(argv[5]),last=std::stoi(argv[6]);
    assert(last>0&&last<=16384&&n<=1u<<18&&L(start)+n<(L(1)<<32));
    std::vector<Observe> windows;
    for(int j=7;j<argc;++j){int t=std::stoi(argv[j]);assert(t>0&&t<=last&&(j==7||windows.back().t<t));windows.emplace_back(t);}
    std::vector<L> stops(last+1);
    L seconds=0,out=0,spill=0,closing=0;
    for(U trial=start;trial<start+n;++trial){
        Ledger x(cap);
        size_t j=0;
        int target=windows[j].t;
        int t=0;
        for(U block=0;t<last;++block){
            auto packet=random_packet(key,domain,trial,block);
            for(auto word:packet){
                for(int l=0;l<8;++l,word>>=4){
                    if(!x.stroke(cap,word&15))goto done;
                    ++t;
                    if(t==target){
                        windows[j].add(x,cap);
                        ++j;
                        target=j<windows.size()?windows[j].t:0;
                    }
                    if(t==last)goto done;
                }
            }
        }
        done:
        x.check(cap,t);
        assert(t==last||x.stock==0);
        ++stops[t];seconds+=t;out+=x.used;spill+=x.spilled;closing+=x.stock;
    }
    std::cout<<"L,"<<n<<','<<seconds<<','<<out<<','<<spill<<','<<closing<<'\n';
    for(int t=0;t<=last;++t)if(stops[t])std::cout<<"T,"<<t<<','<<stops[t]<<'\n';
    for(auto& m:windows)m.write();
}

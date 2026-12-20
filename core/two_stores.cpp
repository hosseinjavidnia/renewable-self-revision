// Two physical stocks. No probabilities, asymptotics, or success windows enter here.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using U32 = std::uint32_t;
using U64 = std::uint64_t;
struct StorePair {
    int bound;
    int amount[2];
    unsigned changes_a=0, changes_b=0, spills[2]={0,0};
    explicit StorePair(int capacity) : bound(capacity), amount{capacity,capacity} {}
    // Code 0 = take at 1, 1 = take at 2, 2 = add at 1, 3 = add at 2.
    bool transact(unsigned code) {
        const unsigned store = code & 1;
        const bool credit = code & 2;
        int &stock = amount[store];
        const int offered=stock+(credit ? 1 : -1);
        spills[store] += (offered>bound);
        stock=std::min(offered,bound);
        if (offered<0 || amount[0]+amount[1]<bound) return false;
        changes_a += !credit;
        changes_b += store==unsigned(credit);
        return true;
    }
    void check(int time) const {
        if (int(amount[0]+amount[1]+spills[0]+spills[1]+2*changes_a)!=2*bound+time
            || int(2*changes_b+spills[0])-int(time+spills[1])!=amount[1]-amount[0]
            || std::min(amount[0],amount[1])<0 || std::max(amount[0],amount[1])>bound
            || amount[0]+amount[1]<bound)
            throw std::runtime_error("physical accounting");
    }
};

// Counter-based Philox4x32, ten rounds. Each block gives 64 ordered pairs of bits.
// The key, job stream, zero-based trial and zero-based block identify the block.
std::array<U32,4> block(U64 key,U32 stream,U32 trial,U32 index) {
    U32 a=index,b=trial,c=stream,d=0;
    U32 k=key,l=key>>32;
    for (int round=0; round<10; ++round) {
        const U64 f=U64(0xD2511F53)*a, g=U64(0xCD9E8D57)*c;
        a=U32(g>>32)^b^k; b=U32(g);
        c=U32(f>>32)^d^l; d=U32(f);
        k+=0x9E3779B9; l+=0xBB67AE85;
    }
    return {a,b,c,d};
}

struct Snapshot {
    int time;
    std::vector<std::array<U32,4>> hist;
    explicit Snapshot(int t) : time(t),hist((t+1)*(t+1)) {}
    void record(const StorePair &s) {
        s.check(time);
        auto &v=hist[(time+1)*s.changes_a+s.changes_b];
        ++v[(s.spills[0]>0)+2*(s.spills[1]>0)];
    }
    void print() const {
        for (int i=0;i<=time;++i)
            for (int j=0;j<=time;++j) {
                const auto &v=hist[(time+1)*i+j];
                if (v[0]|v[1]|v[2]|v[3])
                    std::cout << time << ',' << i << ',' << j << ',' << v[0] << ','
                              << v[1] << ',' << v[2] << ',' << v[3] << '\n';
            }
    }
};

U64 number(const char *s,U64 upper) {
    std::string input(s);
    std::size_t end;
    const auto value=std::stoull(input,&end,10);
    if (std::to_string(value)!=input || end!=input.size() || value>upper)
        throw std::invalid_argument("out of range");
    return value;
}

int main(int argc,char **argv) {
    if (argc<4) throw std::invalid_argument("missing mode or parameters");
    const std::string mode(argv[1]);
    if (mode=="block" && argc==6) {
        for (auto v:block(number(argv[2],UINT64_MAX),number(argv[3],UINT32_MAX),
                         number(argv[4],UINT32_MAX),number(argv[5],UINT32_MAX)))
            std::cout << v << '\n';
        return 0;
    }
    const int cap=number(argv[2],10000);
    if (!cap) throw std::invalid_argument("capacity");
    if (mode=="paths" && argc==4) {
        // Exhaustive physical histories for tiny test cases only.
        const int time=number(argv[3],10);
        for (U32 word=0;word<(1u<<(2*time));++word) {
            StorePair s(cap);
            int i=0;
            while (i<time && s.transact((word>>(2*i))&3)) s.check(++i);
            std::cout << word << ',' << i;
            if (i==time) std::cout << ',' << s.amount[0] << ',' << s.amount[1]
                << ',' << s.changes_a << ',' << s.changes_b << ',' << s.spills[0] << ',' << s.spills[1];
            std::cout << '\n';
        }
        return !std::cout;
    }
    if (mode!="sample" || argc<8)
        throw std::invalid_argument("sample capacity key stream first_trial n t1 ...");
    const U64 key=number(argv[3],UINT64_MAX);
    const U32 stream=number(argv[4],UINT32_MAX),first=number(argv[5],UINT32_MAX);
    const U32 n=number(argv[6],UINT32_MAX);
    if (!n || U64(first)+n>(U64(1)<<32)) throw std::invalid_argument("trial range");
    std::vector<Snapshot> frames;
    for (int i=7;i<argc;++i) {
        const int t=number(argv[i],2048);
        if (!t || (!frames.empty() && frames.back().time>=t))
            throw std::invalid_argument("ordered times");
        frames.emplace_back(t);
    }
    const int final=frames.back().time;
    std::vector<U32> deaths(final+1);
    for (U32 j=0;j<n;++j) {
        StorePair s(cap);
        unsigned next=0;
        std::array<U32,4> r{};
        for (int h=0;h<final;++h) {
            if (!(h&63)) r=block(key,stream,first+j,h>>6);
            const unsigned decision=(r[(h>>4)&3]>>(2*(h&15)))&3;
            if (!s.transact(decision)) { ++deaths[h+1]; break; }
            if (h+1==frames[next].time) frames[next++].record(s);
        }
    }
    std::cout << "t,A,B,none,only1,only2,both\n";
    for (const auto &f:frames) f.print();
    for (int t=1;t<=final;++t)
        if (deaths[t]) std::cout << t << ",death,," << deaths[t] << ",,,\n";
    std::cout.flush();
    return !std::cout;
}

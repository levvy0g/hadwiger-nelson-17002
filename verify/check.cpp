// Standalone check of the pinned JSON in archive order. No libraries beyond C++20.
// Coordinates in ticks. All signed intermediates before wide products fit in 128 bits.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <sstream>
#include <string>
#include <vector>
#ifdef NDEBUG
#error Assertions are required
#endif
using namespace std;
using I = __int128;
using U = unsigned __int128;
using Wide = array<uint64_t,6>;

// Big-endian 384-bit product accumulator. Array comparison is lexicographic.
Wide product(I a, I b, I c) {
    assert(a>=0 && b>=0 && c>=0);
    Wide r{0,0,0,0,uint64_t(a>>64),uint64_t(a)};
    int used=2;
    for (I factor:{b,c}) {
        Wide next{};
        for (int i=0;i<used;i++) {
            U carry=0;
            for (int j=0;j<2;j++) {
                auto &digit=next[5-i-j];
                U t=U(r[5-i])*uint64_t(factor>>(64*j))+digit+carry;
                digit=uint64_t(t);
                carry=t>>64;
            }
            next[3-i]=uint64_t(carry);
        }
        used+=2;
        r=next;
    }
    return r;
}
constexpr I S=1000000000000LL, X=1500000000006LL, Y=3687379087130LL;
constexpr I sep=1000000000004LL;
struct Point {
    I x,y;
    Point operator-(Point b) const { return {x-b.x,y-b.y}; }
};
I dot(Point a,Point b) { return a.x*b.x+a.y*b.y; }
I det(Point a,Point b) { return a.x*b.y-a.y*b.x; }
I sq(Point a) { return dot(a,a); }
using Poly=vector<Point>;
struct Piece { int cell,color; Poly v; I l=X,r=-X,b=Y,t=-Y; };

I tick(string s) {
    if (s=="0") return 0;
    auto i=s.find('/');
    I n=stoll(s.substr(0,i)), d=i==string::npos?1:stoll(s.substr(i+1));
    assert(d>0 && S%d==0);
    return n*(S/d);
}
bool separates(const Poly &a,const Poly &b,Point shift,bool strict) {
    Point prev=a.back();
    for (Point v:a) {
        if (all_of(b.begin(),b.end(),[&](Point x){
            return det(v-prev,x-shift-prev) <= (strict?-1:0);
        })) return true;
        prev=v;
    }
    return false;
}
void distances(const Poly &a,const Poly &b,Point shift) {
    for (Point x:a) {
        Point prev=b.back();
        for (Point v:b) {
            Point p=x-shift-v,e=prev-v;
            assert(sq(p)>=sep*sep);
            if (0<dot(p,e) && dot(p,e)<sq(e)) {
                I c=det(p,e);
                if (c<0) c=-c;
                // Compare c^2 / (|e|^2 S^2) with the reported rational minimum.
                constexpr I den=I(62500000000000LL)*1000000000;
                constexpr I num=I(62500000000500LL)*1000000000+1;
                assert(product(c,c,den)>=product(sq(e),S*S,num));
            }
            prev=v;
        }
    }
}
int main() {
    string raw((istreambuf_iterator<char>(cin)),{});
    for (char &c:raw) if (string("\"[]{}:,").find(c)!=string::npos) c=' ';
    istringstream in(raw);
    string key;
    in>>key;
    assert(key=="cells");
    in>>key;
    vector<Piece> pieces;
    I total=0,blank=0,diam=0;
    for (int k=0;k<13;k++) {
        assert(key=="color");
        int color;
        in>>color>>key;
        assert(key=="pieces" && color==(k==12?0:k%6+1));
        in>>key;
        for (int j=0;j<(color?9:282);j++) {
            Piece p{k,color,{}};
            vector<bool> edges,vertices;
            for (auto *flags:{&edges,&vertices}) {
                assert(key==(flags==&edges?"own_edges":"own_vertices"));
                while (in>>key && (key=="true" || key=="false")) flags->push_back(key=="true");
            }
            assert(key=="polygon" && edges.size()==vertices.size() && edges.size()>=3);
            for (size_t i=0;i<edges.size();i++) {
                string a,b;
                in>>a>>b;
                Point v{tick(a),tick(b)};
                assert(-X<v.x && v.x<X && -Y<v.y && v.y<Y);
                p.v.push_back(v);
                p.l=min(p.l,v.x); p.r=max(p.r,v.x);
                p.b=min(p.b,v.y); p.t=max(p.t,v.y);
            }
            int n=int(p.v.size());
            for (int i=0;i<n;i++) {
                auto v=p.v[i],w=p.v[(i+1)%n];
                for (int h=0;h<n;h++) if (h!=i && h!=(i+1)%n)
                    assert(det(w-v,p.v[h]-v)>0);
                I s=det(w-v,{1000003,1});
                assert(s!=0 && edges[i]==(s>0));
                assert(vertices[i]==(edges[i] && edges[(i+n-1)%n]));
                total+=det(v,w);
                if (!color) blank+=det(v,w);
            }
            pieces.push_back(p);
            in>>key;
        }
    }
    assert(key=="lattice");
    for (I expected:array<I,4>{X,0,0,Y}) { in>>key; assert(tick(key)==expected); }
    assert(!(in>>key));
    assert(total==2*X*Y && blank==4*(I(162652696674LL)*1000000000+935530971));
    int tests=0;
    for (const auto &a:pieces) for (const auto &b:pieces)
    for (int i=-6;i<=6;i++) for (int j=-4;j<=4;j++) {
        Point s{i*X,j*Y},neg{-s.x,-s.y};
        bool same=a.cell==b.cell && !i && !j;
        bool far=a.color && a.color==b.color && !same;
        I gap=max({a.l-b.r-s.x,b.l+s.x-a.r,a.b-b.t-s.y,b.b+s.y-a.t});
        if (same && a.color)
            for (auto v:a.v) for (auto w:b.v) diam=max(diam,sq(v-w));
        if ((&a==&b && same) || gap>(far?sep:0)) continue;
        assert(separates(a.v,b.v,neg,far) || separates(b.v,a.v,s,far));
        if (far) {
            distances(a.v,b.v,s);
            distances(b.v,a.v,neg);
            ++tests;
        }
    }
    assert(diam==20*(I(49999999939440LL)*1000000000+233835553));
    assert(diam*1000000<I(999999999394403LL)*999999999394403LL);
    cout<<"C++20 PASS  390 pieces, exact areas and ownership flags, box [-6,6] x [-4,4]\n"
        <<"0 overlaps, 0 unit contacts, "<<tests<<" ordered separation tests after pruning\n";
}

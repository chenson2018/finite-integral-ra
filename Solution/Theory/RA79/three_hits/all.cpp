// Read the ordinary profiles from high.py. Use GNU C++17.
#include <algorithm>
#include <array>
#include <bitset>
#include <cassert>
#include <iostream>
#include <vector>
using namespace std;

constexpr int cap=512;
using Mask=bitset<cap>;
using Row=array<int,14>;
using Rows=vector<Row>;
using Choices=vector<Mask>;
using Edges=vector<array<Mask,5>>;
using Triple=array<int,3>;
constexpr int opposite[]={0,2,1,4,3};
int bit(int i){return 1<<(i%4);}
// First k entries are columns; entries 12 and 13 are the two masks of
// high neighbour types, positive and negative respectively.
bool triangle(int c,int b,int a){
    if(max({a,b,c})<=2)return a!=b && b==c;
    if(min({a,b,c})>=3)return c!=b || c==a;
    return true;
}
bool edge(Row x,Row y,int c,int k,bool eight){
    for(int i=0;i<k;i++)if(!triangle(c,y[i],x[i]))return false;
    if(c==2||c==4)swap(x,y);
    if(c<=2){
        for(int i=0;i<4;i++){
            if(x[i]<3 && (y[13]&bit(i)))return false;
            if(y[i]<3 && (x[12]&bit(i)))return false;
        }
    }else{
        for(int i=0;i<(eight?8:4);i++)if(x[i]<3 && y[i]==3){
            int hits=bit(i+3);
            if(i>=4)hits|=bit(i+2);
            if((y[12]&~hits) && (y[13]&~hits))return false;
        }
    }
    return true;
}
Mask one(const Rows& Y,const Row& x){
    Mask m;
    for(int i=0;i<(int)Y.size();i++)if(Y[i]==x)m.set(i);
    return m;
}
Choices fixed(const Rows& Y,const Rows& G){
    Choices choices;
    for(auto g:G)choices.push_back(one(Y,g));
    return choices;
}
vector<array<int,2>> need[5];
Rows prune(const Rows& Y,int k,bool eight,Choices C,vector<Triple> required={},bool targets=false){
    int n=Y.size();
    assert(n<=cap);
    for(auto v:C)if(v.none())return {};
    Edges E(n);
    Mask live;
    for(int i=0;i<n;i++){
        live.set(i);
        for(int j=0;j<n;j++)for(int c:{1,3})if(edge(Y[i],Y[j],c,k,eight)){
            E[i][c].set(j);
            E[j][opposite[c]].set(i);
        }
    }
    bool changed=true;
    while(changed){
        changed=false;
        for(int i=0;i<n;i++)if(live[i]){
            bool ok=true;
            for(int c=1;c<=4;c++)if((E[i][c]&live).none())ok=false;
            for(int j=0;j<(int)C.size();j++)
                if((E[i][Y[i][j]]&live&C[j]).none())ok=false;
            if(targets)for(int s:{1,2})for(int j=0;j<4;j++)
                if((Y[i][11+s]&bit(j)) && (E[i][s]&live&C[j]).none())ok=false;
            if(!ok){live.reset(i);changed=true;}
        }
        for(auto v:C)if((v&live).none())return {};
        for(auto [a,b,c]:required){
            bool ok=false;
            for(int i=0;i<n;i++)if(live[i]&&C[a][i]&&(E[i][c]&live&C[b]).any())ok=true;
            if(!ok)return {};
        }
        for(int i=0;i<n;i++)if(live[i])for(int c:{1,3}){
            Mask dest=E[i][c]&live;
            for(int j=dest._Find_first();j<n;j=dest._Find_next(j)){
                for(auto [a,b]:need[c])if((E[i][a]&E[j][b]&live).none()){
                    E[i][c].reset(j);E[j][opposite[c]].reset(i);
                    changed=true;
                    break;
                }
            }
        }
    }
    Rows Z;
    for(int i=0;i<n;i++)if(live[i])Z.push_back(Y[i]);
    return Z;
}
Row high(int t,bool eight){
    Row x={3,3,3,3};
    x[(t+1)%4]=1;
    if(eight)for(int j=0;j<4;j++)x[4+j]=j==(t+1)%4?1:j==(t+2)%4?2:3;
    x[12]=bit(t+1);x[13]=bit(t+2);
    return x;
}
bool marks(Row x,int i,int low,int w){
    if(x[i]<3&&low<3&&(x[i]!=1||low!=2))return false;
    if(w==3)return low<3;
    if(w==4)return x[i]<3;
    return x[11+w]==bit(i+3);
}
Rows first(){
    int n;cin>>n;assert(n==88);
    Rows Y(n),G;
    for(auto &x:Y){
        for(int k=0;k<8;k++)cin>>x[k];
        cin>>x[12]>>x[13];
        assert(cin);
    }
    for(int j=0;j<8;j++)G.push_back(high(j,true));
    Y=prune(Y,8,true,fixed(Y,G),{},true);
    assert(Y.size()==60);
    for(auto x:Y){
        assert((x[12]&(x[12]-1))==0 && (x[13]&(x[13]-1))==0);
        assert(count(x.begin(),x.begin()+4,3)>=3);
    }
    return Y;
}
int single(const Rows& Y){
    // One simultaneous contact, G_0 to L_0, with sign 1.
    Rows Z,G;
    for(auto x:Y)for(int l:{1,2,4})for(int w=1;w<=4;w++)if(marks(x,0,l,w)){
        x[8]=l;x[9]=w;Z.push_back(x);
    }
    int pass=0;
    auto solve=[&](auto&self,int t)->void{
        if(t<8){
            for(auto x:Z){
                auto g=high(t,true);
                g[8]=x[8];g[9]=x[9];
                if(x!=g)continue;
                bool ok=true;
                for(int j=0;j<t;j++)
                    if(!edge(g,G[j],g[j],10,true)||!edge(G[j],g,G[j][t],10,true))ok=false;
                if(ok){G.push_back(g);self(self,t+1);G.pop_back();}
            }
            return;
        }
        Rows U;
        for(auto x:Z){
            bool ok=true;
            for(int j=0;j<8;j++)if(!edge(x,G[j],x[j],10,true))ok=false;
            if(ok)U.push_back(x);
        }
        for(auto l:U){
            if(l[8]!=4||!edge(G[0],l,1,10,true))continue;
            bool ok=true;
            for(auto x:G)if(!edge(x,l,x[8],10,true))ok=false;
            if(!ok)continue;
            G.push_back(l);
            auto live=prune(U,10,true,fixed(U,G),{{0,8,1}});
            G.pop_back();
            if(live.empty())continue;
            pass++;
            int w[]={3,2,1,4};
            for(int i=0;i<4;i++){
                assert((G[i][8]<3)==(i==0));
                assert(G[i][9]==w[i]);
                if(i!=0)assert(l[i]==3);
            }
            int a=l[12],b=l[13];
            assert((l[0]<3 && a==bit(0)&&b==bit(0)) ||
                   (l[0]==2 && a==bit(3)&&b==bit(0)) ||
                   (l[0]==3 && ((a|b)&bit(3))));
        }
    };
    solve(solve,0);
    return pass;
}

using Low=array<array<int,4>,4>;
int matrices=0,shortlist=0,passed=0;
bool possible(Row x,int i,const Low& M){
    for(int j=0;j<4;j++){
        if(x[4+j]!=M[i][j]||(i!=j&&x[j]!=3))return false;
    }
    if(x[i]==3)return (x[12]|x[13])&bit(i+3);
    return (x[12]==bit(i)&&x[13]==bit(i))||
           (x[i]==2&&x[12]==bit(i+3)&&x[13]==bit(i));
}
Choices options(const Rows& Y,const Rows& G,const Low& M){
    auto C=fixed(Y,G);
    C.resize(8);
    assert(Y.size()<=cap);
    for(int k=0;k<(int)Y.size();k++)for(int i=0;i<4;i++)
        if(possible(Y[k],i,M))C[4+i].set(k);
    return C;
}
void combine(const Rows& profiles,const Low& M){
    Rows Y;
    for(auto x:profiles){
        bool ok=true;
        for(int i=0;i<4;i++)for(int j=0;j<4;j++)
            if(!triangle(x[4+i],M[i][j],x[4+j]))ok=false;
        if(ok)Y.push_back(x);
    }
    for(int mask=0;mask<16;mask++){
        Rows G;
        for(int i=0;i<4;i++){
            Row x=high(i,false);
            for(int j=0;j<4;j++)x[4+j]=(i==j)?1+((mask>>i)&1):4;
            G.push_back(x);
        }
        Rows U;
        for(auto x:Y){
            bool ok=true;
            for(int i=0;i<4;i++)if(!edge(x,G[i],x[i],8,false))ok=false;
            if(ok)U.push_back(x);
        }
        auto C=options(U,G,M);
        U=prune(U,8,false,C);
        if(U.empty())continue;
        shortlist++;
        Rows Z;
        for(auto x:U){
            auto expand=[&](auto&self,int i)->void{
                if(i==4){Z.push_back(x);return;}
                for(int w=1;w<=4;w++)if(marks(x,i,x[4+i],w)){
                    x[8+i]=w;self(self,i+1);
                }
            };
            expand(expand,0);
        }
        int w[]={3,2,1,4};
        for(int i=0;i<4;i++)for(int j=0;j<4;j++)G[i][8+j]=w[(4+i-j)%4];
        C=options(Z,G,M);
        vector<Triple> req={{0,4,1},{1,5,1},{2,6,1},{3,7,1}};
        auto solve=[&](auto&self,int i)->void{
            if(i==8){
                if(!prune(Z,12,false,C,req).empty())passed++;
                return;
            }
            Mask v=C[i];
            for(int k=v._Find_first();k<(int)Z.size();k=v._Find_next(k)){
                C[i].reset();C[i].set(k);self(self,i+1);
            }
            C[i]=v;
        };
        solve(solve,4);
    }
}
void all(const Rows& points){
    // Project away the four double-hit columns. Record all four low columns.
    Rows profiles;
    for(auto x:points){
        auto assign=[&](auto&self,int i)->void{
            if(i==4){profiles.push_back(x);return;}
            for(int l:{1,2,4}){
                bool ok=false;
                for(int w=1;w<=4;w++)if(marks(x,i,l,w))ok=true;
                if(ok){x[4+i]=l;self(self,i+1);}
            }
        };
        assign(assign,0);
    }
    sort(profiles.begin(),profiles.end());
    profiles.erase(unique(profiles.begin(),profiles.end()),profiles.end());
    Low M;
    auto rows=[&](auto&self,int i)->void{
        if(i==4){
            for(int j=0;j<4;j++)for(int k=0;k<4;k++)for(int t=0;t<4;t++)
                if(!triangle(M[j][k],M[k][t],M[j][t]))return;
            matrices++;
            combine(profiles,M);
            return;
        }
        for(int a:{1,2,4})for(int b:{1,2})for(int c:{1,2,4})if(a!=4||c!=4){
            M[i][i]=4;M[i][(i+1)%4]=a;M[i][(i+2)%4]=b;M[i][(i+3)%4]=c;
            self(self,i+1);
        }
    };
    rows(rows,0);
}

int main(){
    for(int c=1;c<=4;c++)for(int a=1;a<=4;a++)for(int b=1;b<=4;b++)
        if(triangle(c,b,a))need[c].push_back({a,b});
    auto Y=first();
    cout<<"Ordinary profiles "<<Y.size()<<"\n";
    cout<<"One return "<<single(Y)<<"\n";
    all(Y);
    cout<<"Four returns "<<matrices<<" "<<shortlist<<" "<<passed<<endl;
    assert(matrices==596 && passed==0);
}

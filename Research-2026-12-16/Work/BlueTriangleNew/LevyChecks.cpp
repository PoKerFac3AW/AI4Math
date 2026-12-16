#include <bits/stdc++.h>
using namespace std;
using V=complex<int>;
void curve(vector<V>&v,V z,int d){
 if(!d){v.push_back(z);return;}
 curve(v,z*V(1,-1)/2,d-1);curve(v,z*V(1,1)/2,d-1);
}
int main(){
 const int N=1<<23,H=1024,A=16,B=20,j=6;
 vector<bool> p(N+1,true);p[0]=p[1]=false;
 vector<double>f(N+1,-1);f[0]=0;
 for(int i=2;i<N;i++)if(p[i]){
 for(int k=i+i;k<=N;k+=i)p[k]=false;
 for(long long k=i;k<=N;k*=i)f[k]+=log(i);}
 vector<V> v;
 for(int sign:{1,-1})curve(v,sign*A*(1<<(j/2)),j);
 vector<vector<int>> blocks(B);
 int c=0;
 for(int b=0;b<B;b++)for(V z:v){
 if(abs(z)!=A||z.real()*z.imag()!=0)return 1;
 for(;;){
 int l=N/8+c++*H;if(l+H>=N/2)return 2;
 vector<int>x,y;
 for(int i=l;i<l+H;i++){if(p[i])x.push_back(i);if(p[N-i])y.push_back(N-i);}
 if(min(x.size(),y.size())<A)continue;
 for(int i=0;i<A;i++)blocks[b].push_back(z.real()?x[i]*z.real()/A:y[i]*z.imag()/A);
 break;}}
 using W=array<int,5>;
 vector<W>checks(B);
 for(int b=0;b<B;b++)for(int w:blocks[b]){
 int i=abs(w),s=w>0?1:-1;
 W q={N/i,i%3==1,i%5==1,i%7==1,i<=N/2};
 for(int k=0;k<5;k++)checks[b][k]+=s*q[k];}
 map<W,int> mp;int best=0,u=0,t=0;
 for(int m=0;m<(1<<B);m++){
 W q={};for(int b=0;b<B;b++)if(m>>b&1)for(int k=0;k<5;k++)q[k]+=checks[b][k];
 auto it=mp.emplace(q,m).first;
 int d=__builtin_popcount(m^it->second);
 if(d>best){best=d;u=m;t=it->second;}
 if(best>=11)break;}
 if(!best)return 3;
 vector<int>a(N+1);W w={};
 for(int b=0;b<B;b++){
 int s=((u>>b)&1)-((t>>b)&1);
 for(int i:blocks[b])a[abs(i)]=s*(i>0?1:-1);
 for(int k=0;k<5;k++)w[k]+=s*checks[b][k];}
 long long q=0,pre=0;long double cross=0;
 for(int i=1;i<N;i++){pre+=a[i];q+=pre*a[N-i];cross+=pre*f[N-i];}
 cout<<"N "<<N<<" cell "<<H<<" steps_per_block "<<v.size()<<" active "<<best<<" changed "<<best*v.size()*A<<"\nchecks";
 for(int k:w)cout<<" "<<k;
 long long target=1LL*best*j*(1<<j)*A*A;
 cout<<"\nQ "<<q<<" predicted "<<target<<"\n"<<setprecision(13)<<"delta_plus "<<q+2*cross<<" delta_minus "<<q-2*cross<<endl;
 if(w!=W{}||q!=target||pre!=0)return 4;
}


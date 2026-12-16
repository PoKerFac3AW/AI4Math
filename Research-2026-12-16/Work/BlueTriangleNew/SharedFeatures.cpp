#include <bits/stdc++.h>
using namespace std;
using C=complex<double>;
void fft(vector<C>&z,bool inv){
 int m=z.size();
 for(int i=1,j=0;i<m;i++){int b=m/2;while(j&b)j^=b,b/=2;j^=b;if(i<j)swap(z[i],z[j]);}
 for(int h=1;h<m;h*=2){
 vector<C>w(h);for(int j=0;j<h;j++)w[j]=polar(1.,(inv?1:-1)*M_PI*j/h);
 for(int i=0;i<m;i+=2*h)for(int j=0;j<h;j++){
 C v=z[i+j+h]*w[j];z[i+j+h]=z[i+j]-v;z[i+j]+=v;}}
 if(inv)for(auto&v:z)v/=m;
}
int main(){
 mt19937_64 rng(20261213);
 cout<<setprecision(8)<<"X samples W/X maxAbsS/X exactErr/X maxErr/X rmsErr/X bound99/X distinctBins\n";
 for(int p:{12,15,18}){
 int X=1<<p,M=8*X;
 vector<bool>comp(2*X);
 vector<double>f(2*X,-1),F(2*X+1);
 for(int i=2;i<2*X;i++)if(!comp[i]){
 for(int j=i+i;j<2*X;j+=i)comp[j]=true;
 for(long long j=i;j<2*X;j*=i)f[j]+=log(i);}
 for(int i=1;i<2*X;i++)F[i]=F[i-1]+f[i];
 vector<C>z(M),v(M);double prev=0;
 for(int i=1;i<=2*X;i++){
 double cur=F[i]*min(1.,(2*X-i)/double(X));z[i]=cur-prev;prev=cur;}
 for(int i=0;i<=X;i++)v[i]=1;
 fft(z,false);fft(v,false);
 vector<double>cdf(M);double W=0;
 for(int k=0;k<M;k++){
 z[k]=z[k]*z[k]*v[k]/double(M);
 W+=abs(z[k].real())+abs(z[k].imag());cdf[k]=W;}
 v=z;fft(v,true);double maxS=0,err=0;
 for(int n=0;n<=X;n++){
 v[n]*=M;maxS=max(maxS,abs(v[n].real()));
 if(X<=4096||n%(X/64)==0||n==X-1){
 long double ref=0;for(int i=1;i<n;i++)ref+=f[i]*F[n-i];
 err=max(err,abs(double(ref)-v[n].real()));}}
 if(err>X*1e-7)return 2;
 for(int m:{512,4096,32768}){
 vector<C>b(M);int bins=0;
 for(int j=0;j<m;j++){
 double u=generate_canonical<double,53>(rng)*W;
 int k=min(M-1,int(upper_bound(cdf.begin(),cdf.end(),u)-cdf.begin()));
 double rem=u-(k?cdf[k-1]:0.);
 b[k]+=rem<abs(z[k].real())?C(copysign(1.,z[k].real()),0):C(0,copysign(1.,z[k].imag()));}
 for(C a:b)bins+=a!=C(0,0);
 fft(b,true);double mx=0,ss=0;
 for(int n=0;n<=X;n++){
 double d=(b[n].real()*M*W/m-v[n].real())/X;
 mx=max(mx,abs(d));ss+=d*d;}
 cout<<X<<" "<<m<<" "<<W/X<<" "<<maxS/X<<" "<<err/X<<" "<<mx<<" "<<sqrt(ss/(X+1))<<" "<<W/X*sqrt(2*log(200.*(X+1))/m)<<" "<<bins<<endl;
 }}}

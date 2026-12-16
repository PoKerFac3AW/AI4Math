#include <iostream>
#include <cmath>
#include <vector>
#include <iomanip>
using namespace std;
int main(){
cout<<"X,H,Kstar,pairs,retained,log_ratio_normalized,compressed_normalized,stretched_normalized\n";
for(int j=14;j<=18;j++){
 int n=1<<j; double L=log(n);int H=ceil(L*L),K=floor(n*exp(-pow(L,2./3)));
 vector<bool> composite(2*n+1);vector<int>x; long double th=0;
 vector<double> lg(2*n+1);
 for(int p=2;p<=2*n;p++){
 lg[p]=log(p);if(composite[p])continue;
 for(int a=p+p;a<=2*n;a+=p)composite[a]=true;
 th+=log((long double)p);while(x.size()<size_t(th))x.push_back(p);
 }
 if(x.size()<n)return 1;
 long long cnt=0,tot=0;double a=0,b=0,all=0;
 for(int k=H+1;k<=K;k++){
 double s=log1p(1./k),r=sqrt(k*L);tot+=n-k;
 for(int i=0;i<n-k;i++){
 int d=x[i+k]-x[i]; if(d==0)return 2;
 double z=lg[k]-lg[d]+(d-k)*s;all+=z;
 if(d>L && abs(d-k)>r){cnt++;(d<k?a:b)+=z;}
 }}
 double w=n*L*L;
 cout<<n<<","<<H<<","<<K<<","<<tot<<","<<cnt<<","<<setprecision(9)<<all/w<<","<<a/w<<","<<b/w<<endl;
}}

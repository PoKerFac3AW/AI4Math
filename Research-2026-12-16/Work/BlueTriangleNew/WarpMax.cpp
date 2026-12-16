#include <bits/stdc++.h>
using namespace std;
using R=double;
int main(){
 cout<<setprecision(9)<<"X straight/X min/X max/X supAbs/(XL2) absCheck/X\n";
 for(int X:{8,16,64,256,1024,4096,8192}){
 vector<R>f(X+1,-1),F(X+1);
 vector<bool>com(X+1);
 for(int i=2;i<=X;i++)if(!com[i]){
 for(int j=2*i;j<=X;j+=i)com[j]=true;
 for(long long j=i;j<=X;j*=i)f[j]+=log(i);}
 double S=0;
 for(int i=1;i<=X;i++)F[i]=F[i-1]+f[i];
 for(int i=1;i<=X;i++)S+=f[i]*F[X-i];
 double ans[2],err=0;
 for(int t=0;t<2;t++){
 int sign=t?1:-1;
 vector<double>a(2*X+5,-1e90),b(a);
 vector<vector<unsigned char>> path(X+1);
 a[2*X]=0;
 auto low=[&](int i){return max(2*X-3*i,X-i);};
 auto high=[&](int i){return min(2*X-i,3*(X-i));};
 for(int i=1;i<=X;i++){
 int lo=low(i),hi=high(i);
 path[i].resize(hi-lo+1);
 for(int y=lo;y<=hi;y++){
 int d=1;while(y+d<low(i-1))d++;
 for(int r=d+1;r<=3&&y+r<=high(i-1);r++)if(a[y+r]>a[y+d])d=r;
 b[y]=a[y+d]+sign*f[i]*F[y/2];path[i][y-lo]=d;}
 a.swap(b);}
 ans[t]=a[0]*sign;
 int y=0;long double val=0;
 for(int i=X;i>=1;i--){val+=f[i]*F[y/2];y+=path[i][y-low(i)];}
 if(y!=2*X)return 1;
 err=max(err,abs(double(val)-ans[t]));
 if(X<=16){
 double best=-1e90;
 function<void(int,int,double)> rec=[&](int i,int h,double val){
 if(i==X){if(!h)best=max(best,val);return;}
 for(int d=1;d<=3;d++)if(h-d>=low(i+1)&&h-d<=high(i+1))
 rec(i+1,h-d,val+sign*f[i+1]*F[(h-d)/2]);};
 rec(0,2*X,0);err=max(err,abs(best-a[0]));}
 }
 if(err>1e-7*X||S<ans[0]-1e-8||S>ans[1]+1e-8)return 2;
 cout<<X<<" "<<S/X<<" "<<ans[0]/X<<" "<<ans[1]/X<<" "<<max(-ans[0],ans[1])/X/pow(log(2.*X),2)<<" "<<err/X<<endl;
 }}

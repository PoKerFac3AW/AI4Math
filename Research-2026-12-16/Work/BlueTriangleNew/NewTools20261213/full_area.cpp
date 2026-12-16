#include <bits/stdc++.h>
using namespace std;
int main(){
 ofstream out("data/full_area.csv");out<<"X,n,S_X,diag_X,root_X,mass,after_local,signed_area,local_ratio,mid_mass,mid_local,mid_signed,error_X\n"<<setprecision(14);
 for(int X:{1024,4096,16384}){
 vector<double>f(4*X+4,-1);f[0]=0;vector<bool>c(f.size());
 for(int i=2;i<=4*X;i++)if(!c[i]){
 for(int p=i+i;p<=4*X;p+=i)c[p]=true;
 for(long long p=i;p<=4*X;p*=i)f[p]+=log(i);}
 vector<double>F(f.size()),G(f.size());for(int i=1;i<=4*X;i++){F[i]=F[i-1]+f[i];G[i]=G[i-1]+F[i];}
 auto g=[&](int t){return t>0?G[t]:0.;};
 auto v=[&](int i,int h){return h==1?(i>0?f[i]:0.):(g(i+h-1)-2*g(i-1)+g(i-h-1))/h;};
 double L=log(2.*X),err=0;
 for(int n=X;n<2*X;n++){
 double s=0,d=0;
 for(int i=1;i<n;i++){s+=f[i]*F[n-i];d+=.5*f[i]*f[n-i];}
 double mass=0,net=0,after=0,mm=0,ml=0,ms=0;
 for(int h=1;h<X;h*=2){
 double sum=0,ab=0;
 double x0=0,y0=v(n+h,h);
 for(int i=0;i<n+2*h;i+=2*h){
 double x1=v(i,h),x2=v(i+h,h),y1=v(n-i,h),y2=v(n-i-h,h);
 double det=((x0-x2)*(4*y1+y0+y2)-(y0-y2)*(4*x1+x0+x2))/16;
 sum+=det; ab+=abs(det);x0=x2;y0=y2;}
 mass+=ab;net+=sum;after+=abs(sum);
 if(h>L*L&&h<X*exp(-pow(L,2./3))){mm+=ab;ml+=abs(sum);ms+=sum;}}
 double root=0,pref=0;
 for(int i=0;i<n+X;i+=X){
 double a=v(i,X);root+=(pref+.5*a)*v(n-i,X);pref+=a;}
 double e=abs(s-d-root-net)/X;err=max(err,e);
 out<<X<<","<<n<<","<<s/X<<","<<d/X<<","<<root/X<<","<<mass/X<<","<<after/X<<","<<net/X<<","<<after/mass<<","<<mm/X<<","<<ml/X<<","<<ms/X<<","<<e<<"\n";
 }
 cout<<X<<" error "<<err<<endl;if(err>1e-6)return 1;
 }}

#include <bits/stdc++.h>
using namespace std;
using C=complex<double>;
const double tau=2*acos(-1.);
void run(vector<double> a,string name){
 int n=a.size(),m=2*n;
 vector<C> z(m);
 long double s=0,p=0;
 for(int i=1;i<n;i++){z[i]=a[i];p+=a[i];s+=p*a[n-i];}
 for(int i=1,j=0;i<m;i++){int b=m/2;while(j&b)j^=b,b/=2;j^=b;if(i<j)swap(z[i],z[j]);}
 for(int h=1;h<m;h*=2){
 vector<C>w(h);for(int j=0;j<h;j++)w[j]=polar(1.,-M_PI*j/h);
 for(int i=0;i<m;i+=2*h)for(int j=0;j<h;j++){
 C v=z[i+j+h]*w[j];z[i+j+h]=z[i+j]-v;z[i+j]+=v;}}
 // sum over t=1..n of exp(2pi i kt/m) = -1+i cot(pi k/m) for k odd
 double total=norm(z[0])/2,mass=0,peak=0,mid=0,mm=0;
 for(int k=1;k<n;k+=2){
 C q(-1,1/tan(M_PI*k/m));double v=real(q*z[k]*z[k])/n,e=abs(q)*norm(z[k])/n;
 total+=v;mass+=e;
 if(k>=64 && k<=n/8){mid+=v;mm+=e;peak=max(peak,abs(z[k])/sqrt(n)/log(2+k));}}
 cout<<n<<" "<<name<<" "<<double(s/n)<<" "<<mass/n<<" "<<mid/n<<" "<<mm/n<<" "<<mid/mm<<" "<<peak<<" "<<abs(total-s)/n<<endl;
 if(abs(total-s)>1e-7*n)exit(2);
}
int main(){
 cout<<"N input S/N absBudget/N mid/N midBudget/N signedFraction peakRatio error/N\n";
 for(int l:{16,19,22}){
 int n=1<<l;vector<double>a(n,-1);a[0]=0;
 vector<bool> comp(n);
 for(int i=2;i<n;i++)if(!comp[i]){for(int j=i+i;j<n;j+=i)comp[j]=1;
 for(long long j=i;j<n;j*=i)a[j]+=log(i);}
 run(a,"Lambda-1");
 for(int mode:{0,1}){
 fill(a.begin(),a.end(),0);
 for(int i=n/4;i<3*n/8;i++){
 double x=double(i)/n,u=(x-.25)*8,g=pow(sin(M_PI*u),4),d=32*M_PI*pow(sin(M_PI*u),3)*cos(M_PI*u),r=1+x;
 for(int j=5;j<=l-5;j++){
 double k=1<<j,t=tau*k*(x+x*x/2),b=j*sqrt(k/n);
 a[i]+=b*(g*r*cos(t)+d*sin(t)/(tau*k));
 a[n-i]+=b*g*sin(t)*(mode&&j%2?-1:1);
 }}
 run(a,mode?"alternating":"aligned");
 }}}

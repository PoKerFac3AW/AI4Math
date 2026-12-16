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
vector<double> triangles(vector<double> f){
 int n=f.size(),m=1;while(m<2*n)m*=2;
 vector<C> a(m);copy(f.begin(),f.end(),a.begin());fft(a,false);
 for(auto&v:a)v*=v;fft(a,true);long double sum=0;
 for(int i=0;i<n;i++){sum+=a[i].real();f[i]=sum;}return f;
}
int main(){
 cout<<setprecision(7)<<"X b D blocks retained unaryBits max|S|/X removePowers/X flatten/X sample/X bin/X total/X total/(XD) coarseIntegerErr\n";
 for(int X:{4096,32768,262144}){
 int b=ceil(log(X)),d=b*b,k=(2*X+d-1)/d,n=2*X;
 vector<double>f(n,-1),g=f,u(n),v(n),c(k+1);
 f[0]=g[0]=0;g[1]=0;
 vector<bool>comp(n);
 int count=0;long double base=0;
 for(int i=2;i<n;i++){
 bool prime=!comp[i];
 if(prime){
 for(int j=2*i;j<n;j+=i)comp[j]=true;
 for(long long j=i;j<n;j*=i)f[j]+=log(i);
 g[i]+=log(i);count++;}
 u[i]=b*(double(prime)-1./log(i));
 int old=floor(base/b);base+=1./logl(i);
 v[i]=d*((prime&&count%b==0?1:0)-(int(floor(base/b))-old));
 c[(i+d-1)/d]+=v[i]/d;}
 auto A=triangles(f),B=triangles(g),P=triangles(u),Q=triangles(v),T=triangles(c);
 double ma=0,mp=0,mf=0,ms=0,mb=0,mt=0,me=0;
 for(int i=X;i<n;i++){
 double w=double(d)*d*T[i/d];
 ma=max(ma,abs(A[i]));mp=max(mp,abs(A[i]-B[i]));mf=max(mf,abs(B[i]-P[i]));
 ms=max(ms,abs(P[i]-Q[i]));mb=max(mb,abs(Q[i]-w));mt=max(mt,abs(A[i]-w));
 me=max(me,abs(T[i/d]-round(T[i/d])));}
 cout<<X<<" "<<b<<" "<<d<<" "<<k<<" "<<count/b<<" "<<k+count/b<<" "<<ma/X<<" "<<mp/X<<" "<<mf/X<<" "<<ms/X<<" "<<mb/X<<" "<<mt/X<<" "<<mt/(X*d)<<" "<<me<<endl;
 if(me>1e-5)return 1;
 for(int i:{X,X+1,n-1}){
 long double sum=0,t=0;
 for(int j=1;j<i;j++){sum+=f[j];t+=sum*f[i-j];}
 if(abs(t-A[i])>X*1e-7)return 2;}
 }}

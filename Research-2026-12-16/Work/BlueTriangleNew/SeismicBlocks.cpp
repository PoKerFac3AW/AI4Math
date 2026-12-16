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
 cout<<setprecision(8)<<"X N H low high shifts S/X medianMid/X medianErr/X maxIdentityErr/X\n";
 for(int l:{12,15,18}){
 int X=1<<l; double L=log(2.*X);
 int m=ceil(.45*pow(L,2./3.)/log(2.)),H=X>>m,R=ceil(exp(.25*pow(L,2./3.))),U=floor(H/(L*L));
 vector<double>f(4*X,-1),F(4*X);
 vector<bool>comp(4*X);
 for(int p=2;p<4*X;p++)if(!comp[p]){
 for(int j=2*p;j<4*X;j+=p)comp[j]=true;
 for(long long j=p;j<4*X;j*=p)f[j]+=log(p);}
 for(int i=1;i<4*X;i++)F[i]=F[i-1]+f[i];
 auto z=[&](int i){return i<1?0.:f[i];};
 for(int N:{X,X+1,X+X/3,2*X-1}){
 long double S=0;for(int i=1;i<N;i++)S+=f[i]*F[N-i];
 int count=X==4096?H:31;
 vector<double> mids,errs;double worst=0;
 for(int j=0;j<count;j++){
 int r=(j*7919LL)%H;
 double full=0,mid=0;
 for(int s=r-H;s<N;s+=H){
 if(s+H<=1)continue;
 vector<C>a(H),b(H);double A=0,B=0,Ax=0,By=0,dot=0;
 for(int i=0;i<H;i++){
 double u=z(s+i),v=z(N-s-i);a[i]=u;b[i]=v;
 A+=u; B+=v; Ax+=u*(H-i); By+=v*(i+1);dot+=u*v;}
 // all previous positive x indices; y outside [1,N-1] contributes only when s<=0
 full+=F[max(0,s-1)]*B;
 full+=(B*Ax+A*By)/H-A*B*(H+1)/(2.*H);
 full+=(dot-A*B/H)/2;
 fft(a,false);fft(b,false);
 for(int k=1;k<H/2;k++){
 double im=imag(a[k]*conj(b[k]));
 full+=im/(H*tan(M_PI*k/H));
 if(k>R&&k<U)mid+=im/(M_PI*k);}}
 worst=max(worst,abs(double(S)-full)/X);
 mids.push_back(mid/X);errs.push_back(abs(double(S)-mid)/X);}
 sort(mids.begin(),mids.end());sort(errs.begin(),errs.end());
 cout<<X<<" "<<N<<" "<<H<<" "<<R<<" "<<U<<" "<<count<<" "<<S/X<<" "<<mids[count/2]<<" "<<errs[count/2]<<" "<<worst<<endl;
 if(worst>1e-7)return 2;
 }}}

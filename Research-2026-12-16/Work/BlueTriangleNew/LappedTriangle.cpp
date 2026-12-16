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
 cout<<setprecision(9)<<"X N H origins S/X minMid/X maxMid/X maxBlockReconstructionError/X maxTelescopeError/X\n";
 for(int l:{10,14,17}){
  int X=1<<l; double L=log(2.*X);
  int H=X>>int(ceil(.45*pow(L,2./3.)/log(2.))), M=2*H;
  int R=ceil(exp(.25*pow(L,2./3.))),U=floor(M/(L*L));
  vector<double>f(4*X,-1),F(4*X);vector<bool>comp(4*X);
  for(int p=2;p<4*X;p++)if(!comp[p]){
   for(int j=p+p;j<4*X;j+=p)comp[j]=true;
   for(long long j=p;j<4*X;j*=p)f[j]+=log(p);}
  for(int i=1;i<4*X;i++)F[i]=F[i-1]+f[i];
  auto z=[&](int i){return i<1?0.:f[i];};
  for(int N:{X,X+1,2*X-1}){
   long double S=0;for(int i=1;i<N;i++)S+=f[i]*F[N-i];
   int count=l==10?H:7;
   double lo=1e90,hi=-lo,err=0,tel=0;
   for(int j=0;j<count;j++){
    int r=(7919LL*j)%H;
    double low=0,high=0,exact=0;
    for(int s=r-M;s<N;s+=H){
     if(s+M<=1)continue;
     vector<double>x(M),y(M);
     long double A=0,B=0,Q=0,dot=0;
     for(int i=0;i<M;i++){
      double w=sin(M_PI*(i+.5)/M);x[i]=w*z(s+i);y[i]=w*z(N-s-i);
      A+=x[i];B+=y[i];Q+=A*y[i];dot+=x[i]*y[i];}
     exact+=Q;double ml=1e90,mh=-ml;
     for(double th:{0.,.125,.5,.875}){
      vector<C>a(M),b(M);
      for(int i=0;i<M;i++){C v=polar(1.,-2*M_PI*i*th/M);a[i]=v*x[i];b[i]=v*y[i];}
      fft(a,false);fft(b,false);
      long double full=(A*B+dot)/2,mid=0;
      for(int k=0;k<M;k++){
       double u=k+th;if(u>=M/2)u-=M;
       if(u==0){
        for(int i=0;i<M;i++)full+=double(i)/M*(A*y[i]-B*x[i]);continue;}
       double im=imag(a[k]*conj(b[k]));
       full+=im/(2*M*tan(M_PI*u/M));
       if(abs(u)>R&&abs(u)<U)mid+=im/(2*M_PI*u);}
      err=max(err,double(abs(Q-full)/X));ml=min(ml,double(mid));mh=max(mh,double(mid));}
     low+=ml;high+=mh;
    }
    lo=min(lo,low/X);hi=max(hi,high/X);
    // independently compute residual by projecting cumulative window weights
    vector<double> projected(N+1);
    for(int s=r-M;s<N;s+=H){
     double pref=0;
     for(int i=max(0,1-s);i<M&&s+i<N;i++){
      double w=sin(M_PI*(i+.5)/M);
      pref+=w*f[s+i];projected[s+i]+=w*pref;}}
    long double res=0;for(int i=1;i<N;i++)res+=(F[i]-projected[i])*f[N-i];
    tel=max(tel,double(abs(S-res-exact)/X));}
   cout<<X<<" "<<N<<" "<<H<<" "<<count<<" "<<double(S/X)<<" "<<lo<<" "<<hi<<" "<<err<<" "<<tel<<endl;
   if(err>1e-7||tel>1e-7)return 2;
  }
 }
}

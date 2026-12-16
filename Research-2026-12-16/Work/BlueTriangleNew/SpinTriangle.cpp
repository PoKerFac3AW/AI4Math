#include <bits/stdc++.h>
using namespace std;
struct Q{ double w,x,y,z;
 Q operator*(Q b)const{return {w*b.w-x*b.x-y*b.y-z*b.z,w*b.x+x*b.w+y*b.z-z*b.y,w*b.y+y*b.w+z*b.x-x*b.z,w*b.z+z*b.w+x*b.y-y*b.x};}
 double dist(Q b)const{return hypot(hypot(w-b.w,x-b.x),hypot(y-b.y,z-b.z));}
};
Q gate(double x,double y){
 double a=sin(x),b=sin(y),c=cos(x),d=cos(y);
 return {1-2*a*a*b*b,2*a*c*b*b,-2*a*a*b*d,2*a*c*b*d};
}
int main(){
 cout<<setprecision(10);
 cout<<"N kind t S_scaled actualAngle gateError reverseError identityError\n";
 for(int n:{4093,16384,65537,262144,1048576}){
 int H=1;while(H<n)H*=2;
 int M=n+H; double L=log(2.*n);
 vector<bool> comp(M);vector<double> f(M,-1),g=f;f[0]=g[0]=0;
 for(int p=2;p<M;p++)if(!comp[p]){
 for(int i=2*p;i<M;i+=p)comp[i]=true;
 g[p]+=log(p);for(long long j=p;j<M;j*=p)f[j]+=log(p);}
 for(int kind:{0,1}){
 vector<double>P=kind?g:f;
 for(int i=1;i<M;i++)P[i]+=P[i-1];
 auto conv=[&](int a){long double s=0;for(int i=1;i<a;i++)s+=P[i]*P[a-i];return s;};
 long double s=0;for(int i=1;i<n;i++)s+=(P[i]-P[i-1])*P[n-i];
 double scale=n*L*L, root=(conv(n+H-1)-conv(n-1))/H;
 for(double t:{1.,pow(2.,0.25),5.}){
 Q q{1,0,0,0},r=q;long double angle=0;
 for(int h=1;h<H;h*=2){
 double c=t/(2*sqrt(double(n)*h)*L);
 auto B=[&](int i){return P[i]-P[max(0,i-h)];};
 for(int i=1;i<n+2*h-1;i++){
 double x=c*B(i),y=-c*B(n+2*h-1-i);
 Q v=gate(x,y);
 if(i==1){ Q a{cos(x),sin(x),0,0},b{cos(y),0,sin(y),0},u{cos(x),-sin(x),0,0},w{cos(y),0,-sin(y),0};if((a*b*u*w).dist(v)>1e-12)return 4;}
 q=q*v;r=v*r;angle+=2*x*y;
 }}
 Q want{cos(double(angle)),0,0,sin(double(angle))};
 double err=abs(angle-t*t*(s-root)/scale);
 cout<<n<<" "<<(kind?"prime":"Lambda")<<" "<<t<<" "<<s/scale<<" "<<angle<<" "<<q.dist(want)<<" "<<r.dist(want)<<" "<<err<<endl;
 if(err>1e-8)return 2;}
 }}}


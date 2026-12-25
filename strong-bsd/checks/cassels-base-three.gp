\\ PARI/GP 2.19.1. Only the class group upper bound is needed.
default(parisizemax,600000000)
{
H=y^8-1314*y^4+7776*y^2-27*73^2;
J=y^8-11826*y^4-209952*y^2-11654523;
h=y^8-12*y^6-1260*y^4-132300;
t=Mod(-y^5/420+y^3/35+3*y/2,h);
if(!polisirreducible(h)||!polisirreducible(J)||subst(J,y,t)!=0,error("line field"));
nf=nfinit(H);s=Mod(y,H);
g=[
-199/781830*y^7+43/10710*y^6+337/21420*y^5-859/7140*y^4-66/119*y^3+52/119*y^2+1904163/173740*y-91731/2380,
-57033/86870*y^7-20729/5355*y^6-122231/5355*y^5-480533/3570*y^4+16399/238*y^3+48239/119*y^2-118035394/43435*y-19067637/1190
];
for(i=1,2,
 tp=12-[-8,-1][i]*s-(-73-s^4/3)/(2*s);
 u=tp/Mod(g[i],H)^3;
 if(idealhnf(nf,u)!=matid(8),error("unit"))
);
print("Two point classes represented by units");
ee=ellinit([0,81,0,1530,0]);
N=171360;
if(ellglobalred(ee)[1]!=N||ellrootno(ee)!=1,error("small twist"));
lo=15177/10^6;hi=15180/10^6;
if(lo^2*N>=(2*333/106)^2||hi^2*N<=(2*355/113)^2,error("argument"));
L=98493/10^5;U=98494/10^5;
if(1-hi+hi^2/2-hi^3/6<=L||1-lo+lo^2/2>=U,error("exponential"));
a=ellan(ee,1000);
low=2*sum(j=1,1000,a[j]*if(a[j]>0,L,U)^j/j)-4*U^1001/(1-U);
up=2*sum(j=1,1000,a[j]*if(a[j]>0,U,L)^j/j)+4*U^1001/(1-U);
print("central bounds in hundredths ",[floor(100*low),ceil(100*up)]);
if(low<=399/100||up>=401/100,error("central value"));
}
{
bn=bnfinit(h,1);
print("proposed factors ",bn.cyc);
if(bn.no%9==0,error("upper bound too large"));
if(!bnfcertify(bn,1),error("certification"));
print("Certified a class number upper bound dividing ",bn.no);
}

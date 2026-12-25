\\ Odd index tests for the companion lattice.
{
d=45363;
e=ellinit([0,27*d,0,170*d^2,0]);
P=[-694525123277807699491417470/962684290738440803569,
   2927737064810653034288548175620735656600/29869353825875909826463462536503];
Q=[14139648000/49,1684917065275200/343];
if(!ellisoncurve(e,P)||!ellisoncurve(e,Q),error("points"));
tests=[[13,13,47,13],[37,37,41,37,37,37],[31,31,31,89,31,31,31,31]];
for(i=1,3,
 l=[3,5,7][i];
 for(j=0,l,
   q=tests[i][1+j];
   if(19040*d%q==0||!isprime(q),error("reduction prime"));
   v=if(j==l,Q,elladd(e,P,ellmul(e,Q,j)));
   if(#v!=2 || denominator(v[1])%q==0,error("reduction"));
   E0=ellinit(e,q);
   n=ellcard(E0);
   if(n%l||ellmul(E0,Mod(1,q)*v,n/l)==[0],error("saturation"))
 );
 print("passed for ",l)
);
print("conductor, sign and finite product ",[ellglobalred(e)[1],ellrootno(e),ellglobalred(e)[3]]);
}

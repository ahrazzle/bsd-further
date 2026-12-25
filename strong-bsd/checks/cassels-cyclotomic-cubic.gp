\\ Exact point, local factors and ideal norms over the real cubic field.
check(ok,label)=if(!ok,error(label))
K=nfinit(y^3-3*y+1);
t=Mod(y,K.pol); pr=2-t;
check(K.disc==81 && norm(pr)==3,"field");
C=ellinit([0,81,0,1530,0],K);
r=25*t^2-58*t+31;
P=[r,18*r-51];
check(ellisoncurve(C,P),"point");
h=x*(x+30)*(x+51)-(18*x-51)^2;
check(minpoly(r)==h,"abscissa");
u=nfroots(K,h);
pts=vector(3,j,[u[j],18*u[j]-51]);
check(elladd(C,elladd(C,pts[1],pts[2]),pts[3])==[0],"trace");
forprime(l=37,53,if(l==37||l==53,check(ellcard(ellinit([0,81,0,1530,0],l))==if(l==37,40,44),"torsion")));
X=(ellmul(C,P,2)[1]+51)/pr^2;
den=1/idealnorm(K,idealadd(K,1,X));
check(den==896643136 && norm(X)*den==277163795208169,"double");
check(ellglobalred(C)[3]==256,"Tamagawa");
print("Point and reduction checks passed. Double numerator norm ",norm(X)*den);

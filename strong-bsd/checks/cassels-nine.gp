\\ Check an order-nine ideal class via the two strict directions.
default(parisizemax,800000000)
read("cassels-incidence.gp")
{
red=polredbest(J,1);
nfj=nfinit(red[1]);t0=red[2];
if(subst(J,y,t0)!=0,error("change of variable"));
q7=select(pr->nfmodpr(nfj,t0,pr)==24,idealprimedec(nfj,787));
if(#q7!=1,error("prime choice"));
pr=q7[1];
f=idealfactor(nfj,subst(Q[1]*Q[2],y,t0));
if(vecmax(f[,2]%3),error("ideal cube"));
I0=idealfactorback(nfj,f[,1],f[,2]/3);
target=idealdiv(nfj,I0,idealpow(nfj,pr,48));
\\ Use bnfinit only to find a product generating the fractional ideal.
b9=bnfinit(nfj,1);
candidate=bnfisprincipal(b9,target,7);
if(candidate[1]!=0,error("generator search"));
prod0=candidate[2];M=Map();
for(i=1,matsize(prod0)[1]+1,
 last=i>matsize(prod0)[1];
 fac=idealfactor(nfj,if(last,target,prod0[i,1]));
 c=if(last,-1,prod0[i,2]);
 for(j=1,matsize(fac)[1],
   key=idealhnf(nfj,fac[j,1]);
   old=if(mapisdefined(M,key,&temp0),temp0,0);
   mapput(~M,key,old+c*fac[j,2])
 )
);
if(Mat(M)[,2]!=0,error("fractional ideal mismatch"));
print("Verified 48 times the class above 787 using ",matsize(prod0)[1]," factors and ",#M," prime ideals");
}

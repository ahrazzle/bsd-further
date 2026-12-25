\\ Principal cube-root ideals give unit representatives in the two strict classes.
\\ bnfinit only finds the products. Check them by prime ideals independently.
default(parisizemax,800000000)
read("cassels-three.gp")
checkprincipal(nf,bn,z)={
 my(f=idealfactor(nf,z),p,fac,k,t,M=Map(),d,h,gen);
 if(vecmax(f[,2]%3),error("exponents"));
 f[,2]=f[,2]/3;
 p=bnfisprincipal(bn,idealfactorback(nf,f),7);
 if(p[1]!=0,error("no generator"));
 gen=p[2];
 for(i=1,matsize(gen)[1],
   fac=idealfactor(nf,gen[i,1]);
   for(j=1,matsize(fac)[1],
      k=idealhnf(nf,fac[j,1]);
      d=if(mapisdefined(M,k,&t),t,0);
      mapput(~M,k,d+gen[i,2]*fac[j,2])
   )
 );
 for(j=1,matsize(f)[1],
   k=idealhnf(nf,f[j,1]);
   if(mapget(M,k)!=f[j,2],error("ideal mismatch"));
   mapput(~M,k,0)
 );
 if(Mat(M)[,2]!=0,error("extra prime ideals"));
 print("checked ",matsize(gen)[1]," factors on ",#M," prime ideals");
}

{
red=polredbest(H,1);
if(subst(H,y,red[2])!=0,error("change of generator"));
smallnf=nfinit(red[1]);
bn=bnfinit(smallnf,1);
for(i=1,2,checkprincipal(smallnf,bn,subst(P[i],y,red[2])));
}

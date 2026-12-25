\\ Verify the two strict classes first and reuse the two fields and incidence map.
read("cassels-three.gp")
{
R=377/540609741019177326*y^7 - 47911/18514032226684155*y^6
 -211/108834849116*y^5 - 73019/272087122790*y^4
 -2599/10796394*y^3 + 2965661/3598798*y^2 + 21722249/34748*y + 23542156/595;
z=subst(R,y,s);
fac=idealfactor(nf,z);
if(vecmax(fac[,2]%3),error("ideal valuations"));
opp=z*subst(R,y,-s);
lin=norm(subst(R,y,w));
root=nfroots(nf,x^3-opp);
if(!#root || root[1]^3!=opp,error("opposites"));
root=nfroots(nfl,x^3-lin);
if(!#root || root[1]^3!=lin,error("lines"));
if(nfeltval(nf,z-(1-u-u^2),q)<3,error("local obstruction"));
print("Relaxed class  norm ",factor(norm(z)),"  ideal exponents ",fac[,2]);
print("v(z-1) = ",nfeltval(nf,z-1,q),"  v(z+1) = ",nfeltval(nf,z+1,q));
}

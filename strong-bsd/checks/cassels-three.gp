\\ PARI/GP verifier for cassels-three.md.
\\ Uses no class group or assumed rank-zero formula.
{
D=15121; a=-73*D^2; b=72*D^3;
H=y^8+18*a*y^4+108*b*y^2-27*a^2;
J=y^8+162*a*y^4-2916*b*y^2-2187*a^2;
if(!polisirreducible(H)||!polisirreducible(J),error("fields"));
nf=nfinit(H); nfl=nfinit(J);
P=[
 -235/51486642001826412*y^7 + 61/58774705481537*y^6
 -10/11660876691*y^5 + 18079/15547835588*y^4
 +869/1028228*y^3 + 66075/514114*y^2 - 487717/2482*y - 6223527/68,
 -485/90101623503196221*y^7 - 27851/4114229383707590*y^6
 +563/163252273674*y^5 - 9283/272087122790*y^4
 +3615/1799399*y^3 + 7794643/3598798*y^2 - 20503703/17374*y - 197935261/1190
];
s=Mod(y,H); r=Mod(y,J)/3; v=-(a+r^4)/(2*r);
cubic=x^3-r^2*x^2+(a-2*r*v)*x+(b-v^2);
if((x+r^2)*cubic!=x^4+2*a*x^2+4*b*x-a^2/3,error("line"));
if(poldegree(gcd(cubic,deriv(cubic,x)))!=0,error("roots"));
w=Mod((3*x^2+a)/(2*(r*x+v)),cubic);
if(subst(H,y,w)!=0 || w^2!=Mod(3*x,cubic),error("tangent slopes"));
q=idealprimedec(nf,3)[1]; u=s^3/3;
if(q.e!=8 || nfeltval(nf,u,q)!=1,error("uniformizer"));
h=[-u^8-u^7+u^6+u^4-u^3+u^2-1,-u^4-u^3+u^2+u+1];
for(i=1,2,
 z=subst(P[i],y,s);
 fac=idealfactor(nf,z);
 if(vecmax(fac[,2]%3),error("valuations"));
 opp=z*subst(P[i],y,-s);
 lin=norm(subst(P[i],y,w));
 root=nfroots(nf,x^3-opp);
 if(!#root || root[1]^3!=opp,error("opposites"));
 root=nfroots(nfl,x^3-lin);
 if(!#root || root[1]^3!=lin,error("lines"));
 delta=z/u^(6-3*i);
 if(nfeltval(nf,delta,q)!=0,error("3-unit"));
 e=nfeltval(nf,delta-h[i]^3,q);
 if(e<=16,error("Hensel"));
 print("class ",i,"  norm ",factor(norm(z)),"  ideal exponents ",fac[,2],"  precision ",e)
);
for(i=1,2,
 p=[163,193][i]; t=Mod([70,69][i],p);
 if(subst(H,y,t)!=0 || subst(deriv(H,y),y,t)==0,error("residue place"));
 row=lift(vector(2,j,subst(P[j],y,t)^((p-1)/3)));
 if(row!=[[58,1],[1,108]][i],error("independence"));
 print("p = ",p,"  powers ",row)
);
print("Both certificates passed");
}

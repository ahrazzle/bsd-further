\\ Checks in the opposite slope field and evaluations of unramified characters.
read("cassels-lines.gp")
cubecheck(k,d)={
 my(c=nfroots(k,x^3-d));
 if(!#c||c[1]^3!=d,error("missing cube"));
}
cubicbit(F,p,x0,inv)={
 my(zz,h,v,a0,k=if(p%3==1,1,2));
 if(k==1,zz=Mod(znprimroot(p),p)^((p-1)/3),
    zz=Mod(Mod(1,p)*x,Mod(1,p)*(x^2+x+1)));
 h=zz-zz^2;
 v=if(inv,x0/h,x0*h);
 a0=subst(F,y,v)^((p^k-1)/3);
 if(a0==1,return(0));
 if(a0==zz,return(k));
 if(a0==zz^2,return(3-k));
 error("nonunit")
}
values(k,h,r,c,inv)={
 my(f=factor(abs(norm(Mod(r,h)))),p,x0,bits,res=[0,0],z=Mod(r,h));
 if(vecmax(idealfactor(k,z)[,2]%3),error("ideal exponents"));
 for(i=1,matsize(f)[1],
   p=f[i,1];
   if(!isprime(p)||f[i,2]!=3||poldisc(h)%p==0,error("support"));
   x0=lift(polrootsmod(gcd(Mod(1,p)*r,Mod(1,p)*h),p));
   if(#x0!=1,error("root"));
   bits=vector(2,j,cubicbit(c[j],p,x0[1],inv));
   print("prime ",p,"  root ",x0[1],"  values ",bits);
   res+=bits
 );
 return(res%3)
}
{
Q=[
 829/8586154710304581060*y^7 + 35/280044184941441*y^6
 +64/648207557235*y^5 - 95/2743735692*y^4
 -505/1270164*y^3 - 30713/90726*y^2 - 949063/5110*y - 50499/4,
 74/4054573057643829945*y^7 - 62047/666505160160629580*y^6
 +1571/44078113891980*y^5 - 22601/1632522736740*y^4
 -193/1799399*y^3 + 4493017/21592788*y^2 - 27142501/173740*y + 143641219/2380
];
aa=21457/1351524352547943315*y^7 + 2530651/74056128906736620*y^6
 +8537/544174245580*y^5 + 1923631/272087122790*y^4
 -47555/10796394*y^3 - 71009131/7197596*y^2 - 859912093/173740*y - 584344864/595;
bb=-7607/72982315037588939010*y^7 - 229/2057114691853795*y^6
 +6767/22039056945990*y^5 - 630503/1632522736740*y^4
 -61/5398197*y^3 + 5270843/5398197*y^2 - 21371716/43435*y + 776218307/2380;
cubecheck(nf,Mod(aa,H)/Mod(R,H));
t=Mod(y,J);
qj=idealprimedec(nfl,3)[1];
uj=3/t;
if(qj.e!=8 || nfeltval(nfl,uj,qj)!=1,error("line uniformizer"));
hs=[uj^8-uj^6-uj^5+uj^3-uj^2-uj-1,-uj^7-uj^6+uj^4+uj^3-uj^2-uj+1];
for(i=1,2,
 z=Mod(Q[i],J);
 cubecheck(nfl,z*subst(Q[i],y,-t));
 if(vecmax(idealfactor(nfl,z)[,2]%3),error("unramified"));
 e=nfeltval(nfl,z/uj^(6-3*i)-hs[i]^3,qj);
 if(e<=16,error("local cube"));
 print("line class ",i,"  precision ",e)
);
\\ On the twist by -3, the opposite line slopes are the original s.
vv=-(9*a+s^4)/(2*s);
cc=x^3-s^2*x^2+(9*a-2*s*vv)*x+(-27*b-vv^2);
if((x+s^2)*cc!=x^4+18*a*x^2-108*b*x-27*a^2,error("reverse line"));
ww=Mod((3*x^2+9*a)/(2*(s*x+vv)),cc);
if(subst(J,y,ww)!=0||ww^2!=Mod(3*x,cc),error("reverse slopes"));
cubecheck(nf,norm(subst(Q[1]*Q[2],y,ww)));
cubecheck(nf,norm(subst(bb,y,ww)));
cubecheck(nfl,Mod(bb,J)*subst(bb,y,-t));
if(values(nf,H,aa,Q,0)!=[1,0],error("point class"));
if(values(nfl,J,bb,P,1)!=[1,1],error("line class"));
p=787;
pts=polrootsmod(H,p);lns=polrootsmod(J,p);
if(#pts!=8||#lns!=8,error("splitting"));
N=matrix(8,8,i,j,
 (3*(pts[j]^2/3)^2+a)/(2*pts[j])==(lns[i]/3)*(pts[j]^2/3)-(a+(lns[i]/3)^4)/(2*lns[i]/3));
if(N*vectorv(8,i,1)!=vectorv(8,i,3)||N~*vectorv(8,i,1)!=vectorv(8,i,3),error("degrees"));
B0=Mod(matrix(2,8,i,j,cubicbit(Q[i],p,lift(pts[j]),0)),3);
A0=Mod(matrix(2,8,i,j,cubicbit(P[i],p,lift(lns[j]),1)),3);
print("characters on point field ",lift(B0));
print("characters on line field ",lift(A0));
print("characters after reverse transfer ",lift(B0*N~));
if(matrank(B0)!=2||matrank(A0)!=2||matrank(B0*N~)!=1||A0*N!=0,error("ranks"));
if((B0*N~)[1,]+(B0*N~)[2,]!=0,error("line sum"));
print("Both direct factors checked");
}

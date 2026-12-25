\\ Class group computation conditional on the output of bnfinit.
\\ This is separate from the exact checks in cassels-lines.gp.
default(parisizemax,800000000)
initfield(h)={
 my(r=polredbest(h,1));
 return([bnfinit(r[1],1),r[2]]);
}
coords(bn,s,p)={
 my(q=idealprimedec(bn,p), roots,classes,idx);
 if(#q!=8,error("splitting"));
 roots=vector(8,i,nfmodpr(bn,s,q[i]));
 classes=Mat(vector(8,i,bnfisprincipal(bn,q[i],0)));
 idx=select(i->bn.cyc[i]%3==0,[1..#bn.cyc]);
 return([roots,Mod(vecextract(classes,idx,".."),3)]);
}
incident(s,t,a)={
 my(x0=s^2/3,y0=(3*x0^2+a)/(2*s),r=t/3);
 return(y0==r*x0-(a+r^4)/(2*r));
}
{
D=15121; a=-73*D^2; b=72*D^3;
H=y^8+18*a*y^4+108*b*y^2-27*a^2;
J=y^8+162*a*y^4-2916*b*y^2-2187*a^2;
Q=bnfinit(polredbest(3*y^4+6*a*y^2+12*b*y-a^2));
if(Q.no!=8 || !bnfcertify(Q),error("quartic field"));
[bn,s]=initfield(H);
[bl,t]=initfield(J);
print("conditional class data ",bn.cyc," and ",bl.cyc);
p=787;
[pts,X]=coords(bn,s,p);
[lns,Y]=coords(bl,t,p);
N=matrix(8,8,i,j,incident(pts[j],lns[i],a));
if(N*vectorv(8,i,1)!=vectorv(8,i,3)||N~*vectorv(8,i,1)!=vectorv(8,i,3),error("incidence"));
if(matrank(X)!=matsize(X)[1]||matrank(Y)!=matsize(Y)[1],error("generators"));
print("ranks mod 3 on points, lines, forward and backward ",[matrank(X),matrank(Y),matrank(Y*N),matrank(X*N~)]);
print("conditional strict dimensions ",[matrank(Y)-matrank(Y*N),matrank(X)-matrank(X*N~)]);
}

\\ Two-descent in the new part of four cubic fields of conductor dividing 37*157.
\\ Kummer coordinates (x,x-10) for the curve y^2=x(x-10)(x-17).
forms=[y^3-y^2-1936*y-27539,y^3+y^2-52*y+64,y^3-y^2-1936*y-4303,y^3+y^2-12*y+11];
tors0=[170,-10];tors10=[10,-70];point1=[1,-1];point8=[2,-2];
images(l)=if(l==2,[tors0,tors10,point8],if(l==7,[tors10,point1],[tors0,tors10]));
checklocal()={
  my(L=nfinit(y),pr,V,W);
  forprime(l=2,17,if(19040%l==0,
    V=images(l);pr=idealprimedec(L,l)[1];
    for(u=1,2^#V-1,
      W=vector(2,i,prod(j=1,#V,if(bittest(u,j-1),V[j][i],1)));
      if(nfislocalpower(L,pr,W[1],2)&&nfislocalpower(L,pr,W[2],2),error("local dependence ",l)))));
  1};
\\ Exact signs by root isolation. Supply the integer part of each real root.
rootsK=[[-33,-17,50],[-9,1,5],[-43,-3,45],[-5,1,2]];
signs(f,T,J)={
  my(h=lift(T),t=variable(f),len=#J,D=sum(i=1,poldegree(h),i*abs(polcoef(h,i,t))*60^(i-1)));
  if(!h||poldegree(f)!=len||#Set(J)!=len,error("zero or missing roots"));
  vector(len,i,
    my(a=J[i],b=a+1,m,v,sa=sign(subst(f,t,a)));
    if(abs(a)>=60||sa*subst(f,t,b)>=0,error("interval"));
    while(1,
       m=(a+b)/2;v=subst(h,t,m);
       if(2*abs(v)>D*(b-a),break);
       if(sa*subst(f,t,m)>0,a=m,b=m));
    sign(v))};
gal3(a)=subst(lift(a),y,conjroot);
initfield(k)={
  K=bnfinit(forms[k],1);conjroot=Mod(select(z->z!=y,nfgaloisconj(K))[1],K.pol);
  if(K.disc!=[5809,157,5809,37][k]^2||K.no!=[3,1,3,1][k],error("field"));
  if(gal3(gal3(conjroot))!=Mod(y,K.pol)||conjroot==Mod(y,K.pol),error("Galois"));
  if(!bnfcertify(K)||K.no%2==0,error("class number"));
  Split=select(l->#idealprimedec(K,l)==3,[2,5,7,17]);
  if(Split!=[[5],[2,7],[17],[]][k],error("splitting"));
  U=apply(z->z*norm(z),K.fu);
  if(matrank(Mod(matrix(3,3,i,j,if(j==3,1,signs(K.pol,U[j],rootsK[k])[i]<0)),2))!=3,error("signatures"));
  for(l0=1,#Split,
    my(l=Split[l0],P=idealprimedec(K,l)[1],u=nfbasistoalg(K,bnfisprincipal(K,idealpow(K,P,K.no))[2]));
    if(idealhnf(K,u)!=idealpow(K,P,K.no),error("norm"));
    my(v=gal3(u),w=gal3(v));
    U=concat(U,[u*v,v*w]));
  1};
bitsel(k)={
  initfield(k);
  my(n=#U,rows=List(),P,V,l,m,ans);
  for(i=1,3,listput(rows,concat(vector(n,j,signs(K.pol,U[j],rootsK[k])[i]<0),vector(n))));
  if(!setsearch(Set(Split),2),
    P=idealprimedec(K,2)[1];
    for(i=1,n,listput(rows,concat(vector(n),vector(n,j,nfhilbert(K,U[j],U[i],P)<0)))));
  for(i=1,#Split,
    l=Split[i];V=images(l);
    for(j=1,3,P=idealprimedec(K,l)[j];
      for(t=1,#V,listput(rows,vector(2*n,h,nfhilbert(K,U[1+(h-1)%n],V[t][if(h<=n,2,1)],P)<0)))));
  m=Mod(Mat(Vec(rows)~),2);
  ans=lift(matker(m));
  print(k," class ",K.no," split ",Split," variables ",2*n," rank ",matrank(m)," new ",matsize(ans)[2]);
  ans};
checklocal();
for(i=1,4,bitker=bitsel(i);if(matsize(bitker)[2]!=if(i==1,2,0),error("dimension ",i)));

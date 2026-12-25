\\ Run from strong-bsd/checks. First verify the order-five certificate.
read("row-five.gp");

squaretest(Q, a) = {
  my(data = readvec("row-five.txt"), V = vector(15), rows = List());
  V[1] = -1;
  for (j=2,14, V[j] = Polrev(data[j][2])/data[j][1]);
  V[15] = lift(a);
  forprime (p=1000003,1003000,
    if (denominator(Vec(V[15]))%p == 0, next);
    my(Z = polrootsmod(Q,p));
    for (i=1,#Z,
      my(r = Z[i], row = vector(15));
      if (subst(Q,x,r) != 0 || subst(deriv(Q),x,r) == 0, error("root"));
      for (j=1,15,
        my(v = lift(subst(V[j],x,r)*Mod(1,p)));
        if (v == 0, error("zero residue"));
        row[j] = kronecker(v,p) < 0;
      );
      listput(rows,row);
    );
    if (#rows >= 45, break);
  );
  if (matrank(Mod(matrix(#rows,15,i,j,rows[i][j]),2)) != 15, error("square rank"));
};

smallclasses() = {
  my(Q = x^24+96*x^22+2504*x^20+7200*x^18-121200*x^16-1248000*x^14
         -14362250*x^12-128388000*x^10-354815000*x^8-449040000*x^6
         +624348000*x^4-168192000*x^2+1770125);
  my(K = nfinit(Q), data = readvec("row-ten.txt"));
  if (#data != 37 || nfcertify(K) != [], error("input"));
  my(V = apply(r -> Mod(Polrev(r[2]),Q)/r[1],data), g = lift(V[1]));
  if (subst(Q,x,V[1]) != 0 || subst(g,x,V[1]) != Mod(-x,Q), error("action"));
  my(P = idealhnf(K,37,x-3), I = idealhnf(K,61,x-12));
  my(L = select(z -> z.f == 2,idealprimedec(K,2)));
  if (#L != 1 || idealnorm(K,I) != 61, error("prime"));
  my(B = idealhnf(K,L[1]));
  if (idealmul(K,idealhnf(K,V[2]),idealpow(K,P,6)) != idealpow(K,I,2), error("square"));
  squaretest(Q,V[2]);
  if (idealmul(K,idealhnf(K,V[3]),idealmul(K,B,idealpow(K,P,3))) != I, error("shift"));
  if (idealmul(K,idealhnf(K,V[4]),idealpow(K,P,2)) != idealhnf(K,nfgaloisapply(K,g,P)), error("step"));

  \\ Record principal ideals and all four conjugates of each witness.
  my(S = Map(), count = 0);
  mapput(S,B,5);
  for (i=5,#V,
    my(A = idealhnf(K,V[i]), k = 0, b = 0);
    if (i > 11,
      k = [3,0,2,3,-1,3,0,4,-2,2,-1,2,1,0,4,-1,0,1,-2,1,2,1,-1,3,-2,-3][i-11];
      b = [0,1,0,0,1,0,0,0,1,0,1,0,1,1,0,1,0,1,1,1,0,0,1,0,1,1][i-11];
      A = idealmul(K,A,idealmul(K,idealpow(K,P,k),idealpow(K,I,b)));
    );
    for (j=0,3,
      mapput(S,A,(7^j*(2*k+b))%10);
      A = idealhnf(K,nfgaloisapply(K,g,A));
    );
  );
  forprime (p=2,500,
    L = idealprimedec(K,p);
    for (j=1,#L,
      my(n = p^L[j].f, c);
      if (n > 500 && 1190%p, next);
      if (!mapisdefined(S,idealhnf(K,L[j]),&c), error("missing ",p," ",j));
      if (1190%p == 0 && c != 5*(n == 4), error("bad prime"));
      if (n <= 500, count++);
      if (n < 37 && n != 4 && c, error("early jump"));
    );
  );
  if (count != 113, error("count ",count));
  print("PASS: square rank 15, order 10, 113 prime ideals through norm 500");
};

iferr(smallclasses(),err,print(err);quit(1));

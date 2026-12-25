\\ Verify an order-five class in the dual-row field of y^2 = x(x-10)(x-17).
\\ Run from this directory. Each data row [d,v] represents Polrev(v)/d.

rowpol() = {
  my(E = ellinit([0,-27,0,170,0]), f = subst(elldivpol(E,5),x,y));
  my(u = Mod(y,f), v = u*(u-10)*(u-17), t = (3*u^2-54*u+170)/2);
  my(w = t^2/v+27-2*u, b = t*(u-w)-v, v2 = w*(w-10)*(w-17));
  if (b^2 != v*v2, error("doubling"));
  my(G = lift((x^2+5*(v+v2)/2)^2-5*(v-v2+4*b)^2/4));
  my(R = polresultant(f,G,y), P);
  if (!issquare(R/pollead(R), &P), error("resultant"));
  P = P/pollead(P);
  if (poldegree(P) != 24 || !polisirreducible(P), error("row polynomial"));
  return(P);
};

verify() = {
  my(Q = x^24+96*x^22+2504*x^20+7200*x^18-121200*x^16-1248000*x^14
         -14362250*x^12-128388000*x^10-354815000*x^8-449040000*x^6
         +624348000*x^4-168192000*x^2+1770125);
  my(data = readvec("row-five.txt"));
  if (#data != 16 || !polisirreducible(Q), error("input"));
  my(V = apply(r -> Mod(Polrev(r[2]),Q)/r[1],data), h = lift(V[16]));
  if (subst(rowpol(),x,V[16]/5) != 0 || subst(h,x,-x) != -h, error("map"));
  my(K = nfinit(Q));
  if (nfcertify(K) != [] || K.sign != [4,10], error("maximal order"));
  my(P = idealhnf(K,37,x-3), B = idealhnf(K,37,x+3));
  if (idealnorm(K,P) != 37 || idealhnf(K,V[1]) != idealpow(K,P,5), error("power"));
  if (idealhnf(K,V[15]) != idealmul(K,P,B), error("involution"));
  for (j=2,14, if (idealhnf(K,V[j]) != matid(24), error("unit ",j)));

  my(p = 1001531, roots = [8458,20644,52595,134318,174546,251197,264119,
                          372937,387887,398961,410824,455432,546099,590707]);
  if (!isprime(p) || (p-1)%5, error("residue prime"));
  my(z = znprimroot(p)^((p-1)/5), M = matrix(14,14));
  for (i=1,14,
    my(r = Mod(roots[i],p));
    if (subst(Q,x,r) != 0 || subst(deriv(Q),x,r) == 0, error("simple root"));
    for (j=1,14,
      my(a = subst(lift(V[j]),x,r)^((p-1)/5));
      my(k = 0);
      while (k < 5 && z^k != a, k++);
      if (k == 5, error("residue"));
      M[i,j] = k;
    );
  );
  if (matrank(Mod(M,5)) != 14, error("residue rank"));
  print("PASS: degree 24, signature (4,10), residue rank 14, minus class of order 5");
};

iferr(verify(),err,print(err);quit(1));

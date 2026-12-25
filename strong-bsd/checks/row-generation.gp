\\ Emit one [rational prime, ramification index, residue degree] per stripped prime.
inventory() = {
  my(Q = x^24+96*x^22+2504*x^20+7200*x^18-121200*x^16-1248000*x^14
         -14362250*x^12-128388000*x^10-354815000*x^8-449040000*x^6
         +624348000*x^4-168192000*x^2+1770125);
  my(K = nfinit(Q), primes = List());
  if (nfcertify(K) != [] || K.sign != [4,10], error("maximal order or signature"));
  if (abs(K.disc) != 2^48*5^39*7^16*17^16, error("discriminant"));
  for (i=1,4, if (vecmax(apply(P -> P.f,idealprimedec(K,[2,5,7,17][i]))) > 4, error("degree")));
  forprime (p=2,60000,
    my(factors = idealprimedec(K,p,if(p<=1001,0,1)));
    for (i=1,#factors,
      my(P = factors[i]);
      if (P.f == 1 || p^P.f <= 1001, listput(primes,[p,P.e,P.f]))));
  print(Vec(primes));
};
iferr(inventory(),err,print(err);quit(1));

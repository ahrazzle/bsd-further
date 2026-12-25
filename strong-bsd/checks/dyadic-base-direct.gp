\\ Floating point cross-check of the Python enclosures. PARI/GP 2.19.1.
\\ This uses PARI's own elliptic curve L-function routines.
default(realprecision, 50);
E = ellinit([0, 1, 1, -2, 0]);

check_twist(D, k, lo, hi) = {
  my(T = ellminimalmodel(elltwist(E, D)), data = ellglobalred(T));
  my(sign = ellrootno(T), value = lfun(T, 1, k));
  if (data[1] != 389*D^2 || data[3] != 1 || sign != (-1)^k,
      error("Unexpected conductor, Tamagawa product or root number for D = ", D));
  if (!(lo < 10^7 * value && 10^7 * value < hi),
      error("Leading term outside the Python interval for D = ", D));
  print("D = ", D, ", derivative order ", k, ", value ", value);
};

check_all() = {
  my(w = ellperiods(E), a = abs(w[1])*10^7, b = abs(w[2])*10^7);
  if (!(24902125 < a && a < 24902126 && 19717377 < b && b < 19717378),
      error("Unexpected periods ", w));
  print("Periods ", w);
  check_twist(-8, 0, 27884581, 27884583);
  check_twist(28, 0, 37648474, 37648476);
  check_twist(8, 1, 82503706, 82503726);
  check_twist(-4, 1, 53373391, 53373403);
};

iferr(check_all(), err, print(err); quit(1));
print("All four numerical checks passed.");
quit;

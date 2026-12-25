\\ PARI/GP exact newspace check.  Evaluate with gp -fq three-tangents.gp.
F = mfinit([1088, 2], 0);
T = mfheckemat(F, 3);
U = mfheckemat(F, 7);
if(matsize(T) != [32,32], error("dimension"));
A = matker(T+2);
if(matsize(A) != [32,5], error("T3 kernel"));
B = matinverseimage(A,U*A);
if(A*B != U*A, error("T7 stability"));
if(charpoly(B) != (x-4)*(x-2)^2*x*(x+4), error("T7 characteristic polynomial"));
C = matker(B+4);
if(matsize(C) != [5,1], error("joint eigenspace"));
f = mflinear(F,A*C[,1]);
u = mfcoef(f,1);
if(u == 0, error("normalization"));
print("Newspace dimension ",mfdim(F),", T3 kernel dimension ",matsize(A)[2]);
print("T7 restriction ",factor(charpoly(B)));
print("Normalized coefficients ",mfcoefs(f,15)/u);

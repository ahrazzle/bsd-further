# A zero-frequency bound with an explicit constant

**Research draft, 20 December 2026.** This estimate uses unnormalized integrals. Its explicit constant enters the [height calculation](dyadic-effective.md). The note has no Lean verification or external review.

Use $`N=389`$, the notation of [`dyadic-transfer.md`](dyadic-transfer.md) and **unnormalized** integrals on modular quotients. We prove
```math
\boxed{\displaystyle
   \int_0^\infty|\widehat G_0(y)|^2\,\frac{dy}{y^2}
       \le2\|G\|_2^2,}                                             \tag{1}
```
where $`G`$ has the weight-$`3/2`$ law of §1 there on $`\Gamma_0(4N)`$. The bound holds also with the additional even primitive character $`\eta\bmod b`$ on $`\Gamma_0(bN)`$ for $`b=2^e\ge8`$. For $`b\ge16`$ the constant two can be replaced by one.

In particular, for the primitive diagonal $`M_0(D)`$ of that note,
```math
\begin{split}
    &\left|M_0(D)-4B_0(0)\log\!\left(\frac{2D\sqrt N}{\pi}\right)
                    -2B_0'(0)+4\gamma B_0(0)\right|\\
    &\hspace{22mm}\le
       \frac{8\pi^2}{\sqrt D}
        \sqrt{\frac{(1+1/N)\log(1+\sqrt2)}{\sqrt N}}\ \|F\|_2 .       \tag{2}
 \end{split}
```
The argument requires only the constant term of incomplete Eisenstein series. It does not assume a spectral decomposition for the half-integral weight space.

## 1. The scattering coefficient

For $`\Gamma=\Gamma_0(4N)`$ and trivial $`\eta`$, or $`\Gamma=\Gamma_0(bN)`$ with the extra character, write $`j_\sigma(z)`$ for the factor in $`G(\sigma z)=j_\sigma(z)G(z)`$. For positive lower-left entry it is
```math
j_\sigma(z)=\overline{\eta(d)v_\theta(\sigma)}
                               e^{3i\arg(cz+d)/2}.
```
Let $`\Gamma_\infty`$ be the stabilizer of infinity, including sign. For $`\psi\in C_c^\infty(\mathbb R_{>0})`$ define
```math
E_\psi(z)=\sum_{\sigma\in\Gamma_\infty\backslash\Gamma}
                j_\sigma(z)^{-1}\psi(\Im\sigma z).
```
This is a locally finite sum supported on the image of a compact strip modulo translations. It has the law of $`G`$ by the cocycle rule. Unfolding gives
```math
\langle G,E_\psi\rangle
           =\int_0^\infty\widehat G_0(y)\overline{\psi(y)}
                                  \frac{dy}{y^2}.
```
To compute $`\widehat{E_\psi}_0`$, choose primitive bottom rows with $`c>0`$ besides the identity. Group $`d`$ modulo $`c`$, and use $`u=(X+d/c)/y`$ for the combined horizontal integrals. For
$`\tilde\psi(s)=\int_0^\infty\psi(y)y^{-s}dy/y`$ this gives
```math
\widehat{E_\psi}_0(y)=\psi(y)+\frac1{2\pi i}
          \int_{\Re s=2}\tilde\psi(s)\Phi(s)y^{1-s}\,ds,            \tag{3}
```
where $`\Phi(s)`$ is the product of
```math
\begin{split}
    I(s)&=\int_{\mathbb R} e^{-3i\arg(u+i)/2}(1+u^2)^{-s}du,\\
    S(s)&=\sum_{\substack{c>0\\ {\rm level}\mid c}}
                     \frac1{c^{2s}}
            \sum_{d\in(\mathbb Z/c)^\times}
                  \eta(d)(c/d)\varepsilon_d^{-1}.
 \end{split}
```
Indeed $`y/|cz+d|^2=1/(c^2 y(1+u^2))`$. All exchanges on this line are absolutely convergent.

For the first factor put $`u=\cot\theta`$ to get
```math
I(s)=\int_0^\pi e^{-3i\theta/2}\sin^{2s-2}\theta\,d\theta
       = e^{-3\pi i/4}
         \frac{\sqrt\pi\,\Gamma(s-1/2)\Gamma(s)}
                      {\Gamma(s-3/4)\Gamma(s+3/4)} .              \tag{4}
```
For example $`e^{-3i\arg(u+i)/2}= e^{-3\pi i/4}e^{3i\arctan(u)/2}`$. Thus up to the constant phase the integrand in $`u`$ is $`(1-iu)^{-s-3/4}(1+iu)^{-s+3/4}`$. Use the two Laplace representations and Fourier Plancherel for the resulting functions of the Laplace variable. This gives
$`2\pi\Gamma(2s-1)/(2^{2s-1}\Gamma(s+3/4)\Gamma(s-3/4))`$, the stated expression by duplication.

In $`S(s)`$ write
```math
\varepsilon_d^{-1}=(1-i)/2+(1+i)\chi_{-4}(d)/2.
```
The second summand cancels by $`d\mapsto-d`$ since the remaining symbols are even. The first sums to $`(1-i)\varphi(c)/2`$ if $`\eta(d)(c/d)`$ is trivial on the units, and zero otherwise. For positive $`c`$ divisible by four, the conductor of $`(c/\cdot)`$ divides $`c`$, and the character is trivial exactly at squares, by the fundamental discriminant of the squarefree part. In the untwisted case $`c=m^2,\ 2N\mid m`$, giving
```math
\begin{split}
   \Phi(s)&=-\sqrt{\frac\pi2}
           \frac{\Gamma(s-1/2)\Gamma(s)}
                {\Gamma(s-3/4)\Gamma(s+3/4)}
           \frac{\zeta(4s-2)}{\zeta(4s-1)}
              \prod_{p\mid2N}
               \frac{(1-1/p)p^{2-4s}}{1-p^{1-4s}} .              \tag{5}
 \end{split}
```
The Euler factor comes from summing $`\varphi(m^2)m^{-4s}=m^{2-4s}\prod_{p\mid m}(1-1/p)`$, with positive exponents required at two and $`N`$.

At $`b=8,\ \eta(d)=(2/d)`$ the triviality condition asks that $`2c`$ be square, giving $`c=2m^2,\ 2N\mid m`$. Since $`m`$ is even, $`\varphi(2m^2)=2\varphi(m^2)`$, so the answer is (5) times $`2^{1-2s}`$. At $`b\ge16`$ an even primitive character has order $`b/4\ge4`$, as follows from the cyclic group of units modulo sign. It cannot be canceled by a quadratic symbol and $`\Phi=0`$.

## 2. The boundary line

Move (3) to $`\Re s=1/2`$. There are no residues. The possible pole of $`\zeta(4s-2)`$ at $`s=3/4`$ cancels against $`1/\Gamma(s-3/4)`$, and the pole of $`\Gamma(s-1/2)`$ at $`s=1/2`$ cancels against $`1/\zeta(4s-1)`$. Boundary nonvanishing and a logarithmic-power bound for the reciprocal zeta function on $`\Re(4s-1)\ge1`$ follow from [`dyadic-transfer.md`](dyadic-transfer.md) §4. The numerator zeta function has polynomial growth on $`\Re(4s-2)\ge0`$ in the strip away from its pole, for instance by partial summation with one more integration of the periodic floor error. The gamma quotient has polynomial growth by Stirling's formula. These bounds suffice by rapid decrease of $`\tilde\psi`$.

For $`s=1/2+it`$, $`t\ne0`$, the absolute value of the constant and gamma factors of (5) is
```math
\sqrt{\frac\pi2}
  \left|\frac{\Gamma(it)\Gamma(1/2+it)}
              {\Gamma(-1/4+it)\Gamma(5/4+it)}\right|
         =\sqrt\pi\left|\frac{\Gamma(2it)}{\Gamma(1/2+2it)}\right|.
```
Indeed the denominator has the same absolute value as
$`\Gamma(3/4+it)\Gamma(1/4+it)`$ by the gamma recurrence. Apply duplication in numerator and denominator. By the zeta functional equation
```math
\left|\frac{\zeta(4it)}{\zeta(1+4it)}\right|
           = \frac1{\sqrt\pi}
                        \left|\frac{\Gamma(1/2+2it)}{\Gamma(2it)}\right|.
```
Thus the two ratios cancel in absolute value. Each local factor has absolute value at most one by the triangle inequality in its denominator, and the additional factor at $`b=8`$ has absolute value one. By continuity this gives $`|\Phi(1/2+it)|\le1`$ also at $`t=0`$.

The second term of (3) therefore has $`L^2(dy/y^2)`$ norm at most that of $`\psi`$. This is Mellin Plancherel on the stated line, since $`y=e^u`$ identifies the norm with that of $`e^{-u/2}\psi(e^u)`$ in $`L^2(du)`$. Taking $`G=E_\psi`$ in the unfolded pairing shows
```math
\|E_\psi\|_2^2\le2\|\psi\|_{L^2(dy/y^2)}^2.
```
Duality gives (1). At $`b\ge16`$ the reflected term vanishes, giving the sharper constant.

## 3. The affine approximation to the kernel

Write
```math
b_1(y)=\sum_{d>0\ {\rm odd}}\frac{\chi(d)}d
                               E_1(\pi d^2/(16Ny)),
 \qquad B(y)=b_1(y)-N^{-1} b_1(y/N^2)
```
as in [`dyadic-transfer.md`](dyadic-transfer.md). Define
```math
b_\infty(y)=L(1,\chi)(\log(16Ny/\pi)-\gamma)+2L'(1,\chi),
              \qquad K(y)=b_1(y)-b_\infty(y).
```
We claim
```math
0\le K(y)\le\frac\pi2 E_1(\pi Ny).         \tag{6}
```
First $`K(y)\to0`$ as $`y\to\infty`$. Indeed the Mellin integral for $`b_1`$ is
```math
\frac1{2\pi i}\int_{\Re w=1}
          \frac{\Gamma(w)}w\left(\frac{16Ny}{\pi}\right)^w
                                    L(1+2w,\chi)\,dw .
```
Move to $`\Re w=-1/4`$ to obtain $`b_\infty`$ from the residue. The bounded partial sums of $`\chi`$ give polynomial vertical bounds and the gamma function gives exponential decay.

Put $`t=1/(16Ny)`$ and $`S(t)=\sum_{d>0}\chi(d)d^{-1}\exp(-\pi t d^2)`$. Thus $`y b_1'(y)=S(t)`$, with $`S(0)=L(1,\chi)=\pi/4`$ by the alternating series estimate. Poisson summation gives
```math
\sum_{d\in\mathbb Z}\chi(d)d e^{-\pi t d^2}
     =\frac1{8t^{3/2}}\sum_{j\in\mathbb Z}\chi(j)j
                                          e^{-\pi j^2/(16t)} .
```
Indeed the Fourier transform of $`x e^{-\pi t x^2}`$ is
$`-i\xi t^{-3/2}e^{-\pi\xi^2/t}`$, and the character sum at frequency $`j`$ modulo four is $`2i\chi(j)`$. Integrate the formula for $`-S'(t)`$ from zero to $`t`$ to get
```math
L(1,\chi)-S(t)=\frac\pi2\sum_{j>0}\chi(j)
                 \operatorname{erfc}(j\sqrt{\pi Ny}).
```
Here $`\operatorname{erfc}(x)=(2/\sqrt\pi)\int_x^\infty e^{-u^2}\,du`$. The Poisson sum is absolutely integrable on this interval. The last alternating sum is between zero and its first term, and $`\operatorname{erfc}(x)\le e^{-x^2}`$ for $`x\ge0`$ by shifting the integration variable. Since $`K(\infty)=0`$, integration against $`dy/y`$ proves (6).

Consequently
```math
\begin{split}
 B(y)&= B_\infty(y)+K_N(y),\\
 B_\infty(y)&=L_N(1)(\log(16Ny/\pi)-\gamma)+2L_N'(1),\\
 K_N(y)&=K(y)-N^{-1}K(y/N^2),\\
 \int_0^\infty K_N(y)^2\,\frac{dy}{\sqrt y}
   &\le (1+1/N)\frac{2\pi^2}{\sqrt N}\log(1+\sqrt2).              \tag{7}
 \end{split}
```
For the last inequality drop the nonpositive cross term and use (6) with
```math
\int_0^\infty E_1(t)^2\,\frac{dt}{\sqrt t}
        =\sqrt\pi\int_1^\infty\int_1^\infty
                 \frac{du\,dv}{uv\sqrt{u+v}}
        =8\sqrt\pi\log(1+\sqrt2).
```
The last evaluation follows on $`v\ge u`$ by putting $`v=ux`$, then doubling.

## 4. Application to the primitive diagonal

For $`F=y^{5/4} f_{\rm odd}\overline\theta`$ of [`dyadic-transfer.md`](dyadic-transfer.md) §2,
```math
\widehat F_0(y)=2 y^{5/4}\sum_{x>0\ {\rm odd}}
                              a_{x^2} e^{-4\pi x^2y}.
```
In particular
```math
\int_0^\infty y^{-5/4+w}\widehat F_0(y)\,dy
      =\frac{2\Gamma(1+w)}{(4\pi)^{1+w}}A(1+w) .                    \tag{8}
```
The equality holds first by termwise integration for $`\Re w>0`$. At infinity the Fourier coefficient decays exponentially, and at zero (1) gives absolute convergence of the left side for $`\Re w>-1/4`$ by Cauchy–Schwarz. Thus this also continues $`A(s)`$ holomorphically to $`\Re s>3/4`$.

By the integral for (4) of [`dyadic-transfer.md`](dyadic-transfer.md), applied at $`v=0`$ before scaling the height variable,
```math
M_0(D)=4\pi\int_0^\infty
                         y^{-5/4}\widehat F_0(y)B(D^2y)\,dy .
```
Inserting $`B_\infty`$ gives exactly the two main terms of (2), by (8) and its derivative at zero. Here $`B_0(w)=A(1+w)L_N(1+2w)`$. The remaining absolute error is at most
```math
4\pi
       \left(\int_0^\infty|\widehat F_0(y)|^2\frac{dy}{y^2}\right)^{1/2}
       \left(\int_0^\infty K_N(D^2 y)^2\frac{dy}{\sqrt y}\right)^{1/2}.
```
The second integral is $`1/D`$ times the one in (7). Substitution of (1) and (7) proves (2).

OpenAI Codex and Cinna Davis. See [sources and assumptions](../SOURCES.md) and the [project citation](../../README.md).

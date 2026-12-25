"""Exact Laguerre certificates for dyadic-packing.md."""
from math import factorial,comb,lcm
from fractions import Fraction as Q

def laguerre(n,a):
    d=len(a)-1
    return [(-2)**k*(factorial(n+d-1)//factorial(n+k-1))*
            sum(comb(i,k)*a[i] for i in range(k,d+1)) for k in range(d+1)]


def subdivide(b,depth=0):
    if min(b)>=0:
        return 1
    assert b[0]>0 and b[-1]>0 and depth<32,(depth,b[0],b[-1])
    left,right=[],[]
    while b:
        left.append(b[0]<<(len(b)-1))
        right.append(b[-1]<<(len(b)-1))
        b=[x+y for x,y in zip(b,b[1:])]
    return subdivide(left,depth+1)+subdivide(right[::-1],depth+1)


def positive(p,x):
    d=len(p)-1
    q=[sum(comb(i,k)*p[i]*x**(i-k) for i in range(k,d+1))/comb(d,k)
       for k in range(d+1)]
    m=lcm(*(b.denominator for b in q))
    return subdivide([int(b*m) for b in q])


def height(v):
    return Q(1,2)+Q(1098,1000)*Q(10,32*64)+Q(693,1000)*(Q(27*v,1024)-Q(max(0,v-32),256))


def check(n,alpha,v,step,B):
    J=len(B)-1
    d=len(B[0])-1
    assert all(len(a)==d+1 for a in B)
    count=0
    for j in range(J+1):
        count+=positive(laguerre(n,B[j]),Q(0))
        a=[2*B[0][k]+sum(B[i][k] for i in range(1,j+1))-
           (B[j+1][k] if j<J else 0) for k in range(d+1)]
        b=[t*(-1)**k for k,t in enumerate(a)]
        count+=positive(laguerre(n,[-t for t in b]),height(v+step*j)/alpha)
    assert sum(b)>0 and sum(B[0])>0
    lower=(Q(314159,100000)*alpha)**n*Q(2*sum(B[0]),sum(b))
    bound=Q(28467*32,1) if n==8 else Q(113300,32)
    goal=7943000000 if n==8 else 42882
    assert bound/lower<goal
    print("rank, subdivisions, rounded bound",2*n,count,goal)


def pi_bound():
    def arctan(x,m):
        return sum((-1)**j*Q(x)**(2*j+1)/(2*j+1) for j in range(m))
    assert 16*arctan(Q(1,5),6)-4*arctan(Q(1,239),3)>Q(314159,100000)


B16 = [
    [105209117011, -40241177183, -81038545568, 21966916512, 51895051674, -18894203444, -26957570441, 12437501008, 13655868923, -8832450738, -5988413296, 5271446848, 2368465611, -3042600427, -671493303, 1333846484, 102948255, -464456592],
    [37005637217, 18414470845, -20989091125, -19554255757, 10593586665, 13413582499, -3986160748, -7875452654, 1739701881, 4305645690, -572129544, -2166358905, 220056879, 956216089, -15044598, -319565950, -11523360, -404912],
    [15122515616, 16936788553, 1680501027, -9069124972, -3920077758, 3861263371, 3272918246, -1264126248, -2047919398, 195668813, 1113643343, 92400547, -578808916, -175805955, 249181432, 120057071, -91056228, -75915851],
    [4779697623, 7666937759, 4217911607, -1466709532, -3149086417, -894779546, 1148073849, 865019620, -282300136, -549901505, -32132018, 282829688, 128983798, -77533750, -71720570, 6371439, 20445312, -299975],
]

B8 = [
    [192554210915, 132735946300, -3266874609, -69670911121, -43481963555, 586837232, 14483527272, 4507558505, -4593723046, -4101128003, -4662358, 1469513198, 463207236, -479073994, -438506825, -118326873],
    [44681726946, 66609601978, 56383726037, 28518669790, 4615583008, -5345688408, -4372574617, -301674546, 1877750715, 1556936433, 363731906, -374254595, -420943801, -195311787, -38498122, -3019866],
    [17980439661, 32220144814, 34559057719, 26031307726, 13346341550, 2903633888, -2368514919, -3169052973, -1806525486, -338541351, 346077445, 322920381, 63670094, -102189480, -102528808, -40402490],
    [7082811927, 13421934895, 15615404412, 13019033808, 7592165590, 2044133979, -1604376224, -2829351932, -2266408586, -1037309121, -9844037, 450852848, 445193477, 239662103, 68670697, -299938],
]

if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    pi_bound()
    check(8,Q(12,100),23,4,B16)
    check(4,Q(14,100),27,8,B8)

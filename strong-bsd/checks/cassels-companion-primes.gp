\\ Prime coefficients of the original form, including its odd bad primes.
e=ellinit([0,-27,0,170,0]);
forprime(p=3,52000000,print(p," ",ellap(e,p)))

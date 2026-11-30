from math import gcd

def f(n):
    return (n*n - n + 4)//2

def survivors(start, modulus):
    return [i for i in range(50) if gcd(f(start+i), modulus) == 1]

phases = list(range(60))
period, modulus = 60, 30
for p in [17, 19, 23]:
    phases = [a+period*k for a in phases for k in range(p)
              if len(survivors(a+period*k, modulus*p)) >= 15]
    period, modulus = period*p, modulus*p
    print(period, sorted(phases))

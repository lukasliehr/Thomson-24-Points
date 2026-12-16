"""Integer Bernstein test of the two-variable scalar comparison."""
from math import comb, factorial
from fractions import Fraction


def mul(A,B):
    C = {}
    for (i,j),a in A.items():
        for (k,l),b in B.items():
            C[i+k,j+l] = C.get((i+k,j+l),0)+a*b
    return C


def residual():
    # 1000 N and 1000 P, with v^2 = 1-2 z-2 w.
    N = {(0,0):1428, (1,0):-3070, (0,1):-3284}
    P = {(0,0):1428, (1,0):1214, (0,1):1000, (2,0):1500,
         (1,1):2358, (3,0):1965, (0,2):380, (2,1):3350, (4,0):1150}
    v = {(0,0):1, (1,0):-2, (0,1):-2}
    R = mul(N,N)
    for k,c in mul(mul(P,P),mul(v,mul(v,v))).items():
        R[k] = R.get(k,0)-c
    return {k:c for k,c in R.items() if c}


def center(R):
    # R = z^4 A + z^2 w B + w^2 C on the central box.
    main = [0]*3
    err = [0]*3
    for (i,j),v in R.items():
        k = min(j,2)
        d = i+j-4+k
        assert i >= 4-2*k and d >= 0
        if d == 0:
            main[k] += v
        else:
            err[k] += Fraction(abs(v),100**d)
    a = main[0]-err[0]
    b = abs(main[1])+err[1]
    c = main[2]-err[2]
    assert a > 0 and 4*a*c > b*b


def axis(p,q,n):
    # Transform the monomials on [p/100,q/100]. Common scale n! 100^n.
    T = []
    for i in range(n+1):
        col = [comb(i,j)*p**(i-j)*(q-p)**j*100**(n-i) for j in range(i+1)]
        T.append([sum(col[j]*comb(k,j)*(factorial(n)//comb(n,j)) for j in range(i+1))
                  for k in range(n+1)])
    return T


def halve(table):
    # Split the first axis by de Casteljau, clearing its midpoint denominators.
    A,B = [],[]
    for _ in range(len(table)):
        d = 2**(len(table)-1)
        A.append([d*t for t in table[0]])
        B.append([d*t for t in table[-1]])
        table = [[a+b for a,b in zip(u,v)] for u,v in zip(table,table[1:])]
    return A,B[::-1]


def verify():
    R = residual()
    center(R)
    assert 1428*(100-2*34)-214*(34+4)>0
    z = axis(-69,69,max(i for i,j in R))
    w = axis(-24,4,max(j for i,j in R))
    table = [[sum(c*z[i][k]*w[j][l] for (i,j),c in R.items())
              for l in range(len(w))] for k in range(len(z))]

    def count(tab,a,b,c,d,scale):
        if a+c > 34*scale or max(-a,b,-c,d) <= scale:
            return 1
        if min(map(min,tab)) >= 0:
            return 1
        assert scale < 2**18
        total = 0
        for A,x,y in zip(halve(tab),(2*a,a+b),(a+b,2*b)):
            for B,u,v in zip(halve(list(zip(*A))),(2*c,c+d),(c+d,2*d)):
                total += count(list(zip(*B)),x,y,u,v,2*scale)
        return total

    print("Scalar inequality verified in",count(table,-69,69,-24,4,1),"leaves.")


if __name__ == "__main__":
    verify()

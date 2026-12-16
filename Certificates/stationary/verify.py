"""Stationary comparison for N=24. Standard library only, no optimizer."""
from itertools import combinations, combinations_with_replacement
from symmetry import m, variables, pid, scale, margin, read, verify_positive
from scalar import verify as scalar
from check import candidate, derivatives, cross, dot, positive, zeros, one, zero, half, dec

r = dec(".37")
r2 = r*r
tau = dec("1.04")
alpha, gamma = dec(".55"), dec(".214")


def pair_data(frame):
    # All pairs are translates of one of (0,j) under the octahedral action.
    values = {}
    for j in range(1,24):
        G = [[dot(a,b) for b in frame[j]] for a in frame[0]]
        s = G[2][2]
        u2 = 2-2*s
        e = u2.inv()
        L = [G[0][2], G[1][2], zero, G[2][0], G[2][1], zero]
        assert dec(".69")*dec(".69")*u2*u2 > r2*dot(L,L)
        assert dec(".48")*u2 > (1+s)*r2 and dec(".16") > r2
        if not dec(".34")*u2 > dec(".811")-s:
            assert u2.sqrt() > (2*r2).sqrt()+(dec(".32")*u2).sqrt()

        Q = zeros(6)
        for k in range(6):
            Q[k][k] = -s*half
        for a in range(3):
            for b in range(3):
                Q[a][3+b] = Q[3+b][a] = half*G[a][b]
        Z = [[e*a*b for b in L] for a in L]
        fac = r2*e*e*e.sqrt()
        A = [[dec(".38")*Q[a][b]+dec("3.35")*Z[a][b]+gamma*half*u2*(a==b)
              for b in range(6)] for a in range(6)]
        idx = [0,1,2,3*j,3*j+1,3*j+2]
        for a,b,c,d in combinations_with_replacement(range(6),4):
            if a >= 3:
                break
            key = idx[a],idx[b],idx[c],idx[d]
            value = zero
            for i,k,l in ((b,c,d),(c,b,d),(d,b,c)):
                value += half*(Q[a][i]*A[k][l]+A[a][i]*Q[k][l])+dec("1.15")*Z[a][i]*Z[k][l]
            # Three times the fully symmetric coefficient.
            values[key] = values.get(key,zero)+fac*value
    return values


def coefficients(frame, G):
    # Adjust the two penalties in the earlier local calculation from 8,5 to 7,1.
    B, M, C, _ = derivatives(frame)
    W = [cross(f[2],v) for f in frame for v in f]
    for i in variables:
        for j in variables:
            B[i][j] -= 4*dot(W[i],W[j])+(i == j and i%3 == 2)
    for i in range(24):
        M[i][i] -= 1
    positive(B)
    extra = pair_data(frame)
    compare(B,M,C,extra,G,r,alpha,1-gamma)


def compare(B,M,C,extra,G,r,alpha,cubic_factor):
    r2 = r*r
    def close(expected, actual, mult=1):
        err = expected*scale-actual
        assert abs(err.m)+err.r < 2*mult*one.m

    def base(a,b,c,d):
        v = zero
        if a == b:
            v += alpha*half*B[c][d]
        if c == d:
            v += alpha*half*B[a][b]
        if a == b and c == d:
            v -= r2*dec(".25")*M[a//3][c//3]
        return v

    for a in range(3):
        for b in variables:
            close((1-alpha)*B[a][b], G[a][b])
        for b,c in combinations_with_replacement(variables,2):
            x = G[a][pid[b,c]]+G[b][pid[a,c]]+G[c][pid[a,b]]
            close(3*r*cubic_factor*C[a][b][c], 2*x, 3)
        for b,c,d in combinations_with_replacement(variables,3):
            x = G[pid[a,b]][pid[c,d]]+G[pid[a,c]][pid[b,d]]+G[pid[a,d]][pid[b,c]]
            val = base(a,b,c,d)+base(a,c,b,d)+base(a,d,b,c)
            # Pair data use sorted coefficient indices, including the first one.
            val += extra.get(tuple(sorted((a,b,c,d))),zero)
            close(val,x,3)
    assert m == 72 and 612**2 > m**3
    assert (margin-2*(m+306))*one > dec(".00004")*(1+2*gamma)*scale
    assert (margin-2*(m*m+306))*one > dec(".00004")*scale
    print("Quadratic, cubic and quartic coefficients verified.")


def run():
    scalar()
    frame = candidate()
    G = read()
    coefficients(frame,G)
    verify_positive(G)
    assert one > r2 and 8*one > 3*tau*tau and 16*r2-r2*r2 > 2*tau*tau
    a = 2*(8*one).sqrt()+r
    assert 38*one > a*a
    print("Stationary comparison verified under the 0.811 product bound.")
    print("Position radius 0.37, Gram radius 1.04, growth 0.00004.")


if __name__ == "__main__":
    run()

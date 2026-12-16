#!/usr/bin/env python3
"""Independent exact expansion of the unpriced, all-roles 24-site comparison.

This audits the algebra on the declared shell and diagonal band. The geometric,
force and global moment inequalities, and the final stationary theorem, are
separate premises. No compiled project library or optimizer is used.
"""
import argparse
import hashlib
import json
import lzma
import math
import sys
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from importlib import import_module
from itertools import combinations, permutations, product
from pathlib import Path

from flint import fmpq as Q, fmpq_poly as R, fmpq_mpoly_ctx

if not __debug__:
    raise RuntimeError("Run with assertions enabled")
sys.dont_write_bytecode = True

N = 24
U = Q(223347074052, 10**9)
CAP = Q(811, 1000)
MIN_EDGE = Q(4112, 10000)
HALF = Q(1, 2)
ZERO = R([])
X = R([0, 1])
C = fmpq_mpoly_ctx.get(["a", "b", "c"])
AXIS = C.gens()
one = C.constant(1)
T = [R([1]), X]
for _ in range(24):
    T.append(2 * X * T[-1] - T[-2])


def rat(t):
    if isinstance(t, str):
        t = Fraction(t)
    assert not isinstance(t, (float, bool))
    return Q(int(t.numerator), int(t.denominator))


def decimal(t, n, up=False):
    a, b = int(t.numerator) * 10**n, int(t.denominator)
    u = -((-a) // b) if up else a // b
    return ("-" if u < 0 else "") + f"{abs(u) // 10**n}.{abs(u) % 10**n:0{n}}"


def key(i, j):
    return (i, j) if i < j else (j, i)


def coordinates(interval):
    a, b = interval
    assert -1 <= a < b < 1
    return R([(a + b) / 2, (b - a) / 2])


def univar(p, x):
    return sum(c*x**n for n,c in enumerate(p.coeffs()))


def mon(p, axis):
    return C.from_dict({tuple(k if i == axis else 0 for i in range(3)): v
                        for k, v in enumerate(p.coeffs()) if v})


def raw(p):
    return C.from_dict({e: rat(v) for e, v in p.items() if v})


CHEB = [[mon(t, j) for t in T] for j in range(3)]


@lru_cache(None)
def convert(n):
    """Expansion of x**n obtained by pairing opposite complex exponentials."""
    if not n:
        return ((0, Q(1)),)
    return tuple((n - 2*r, Q(math.comb(n, r), 2**(n - (r*2 != n)))) for r in range(n//2 + 1))


@lru_cache(None)
def multi(e):
    return tuple(((a, b, c), u*v*w) for (a, u), (b, v), (c, w) in product(*map(convert, e)))


def lower(p):
    terms = {}
    if isinstance(p, R):
        for n, v in enumerate(p.coeffs()):
            if v:
                for j, c in convert(n):
                    terms[j] = terms.get(j, 0) + c*v
        center = terms.pop(0, Q(0))
    else:
        for e, v in p.terms():
            for j, c in multi(tuple(map(int, e))):
                terms[j] = terms.get(j, 0) + c*v
        center = terms.pop((0, 0, 0), Q(0))
    return center - sum(abs(v) for v in terms.values())


def unpack_matrix(record, n=None):
    rows, e = record["m"], record["e"]
    assert type(e) is int and 0 <= e <= 4096
    assert n is None or len(rows) == n
    assert all(len(row) == len(rows[0]) and all(type(x) is int for x in row) for row in rows)
    return rows, 4**e


def gram(record, n):
    rows, den = unpack_matrix(record, n)
    return [[Q(sum(x*y for x, y in zip(a, b)), den) for b in rows] for a in rows]


@lru_cache(None)
def basis(d):
    return [CHEB[0][i]*CHEB[1][j]*CHEB[2][n-i-j]
            for n in range(d+1) for i in range(n+1) for j in range(n-i+1)]


def squares(record, b):
    """Expand each column directly before squaring it."""
    rows, den = unpack_matrix(record, len(b))
    return sum((sum(c*v for c, v in zip(col, b) if c)**2 for col in zip(*rows)), 0) * Q(1, den)


def real_power(k, u, v, w):
    """Real part of (r + i sqrt(det))**k."""
    r = w - u*v
    det = (1-u*u)*(1-v*v) - r*r
    return sum(math.comb(k, 2*j)*r**(k-2*j)*(-det)**j for j in range(1+k//2))


def norm_box(coeffs):
    return tuple(map(rat, coeffs.split(","))) if coeffs else None


class Domains:
    """Derive the graph, closed product boxes, and all role supports from the labels."""

    def __init__(self, cfg, shell, band):
        self.pairs = list(combinations(range(N), 2))
        seed = (10**30, 512488305191310234004645741210, 290468124012041467714135265812)
        assert tuple(cfg.seed) == seed and sorted(p[0] for p in cfg.group) == list(range(N))
        self.perms = cfg.group
        self.to = {p[0]: p for p in self.perms}
        assert all(sorted(p) == list(range(N)) for p in self.perms)
        self.center = {e: rat(t) for e, t in cfg.cent.items()}
        self.H = [{j for j in range(N) if i != j and self.center[key(i, j)] > Q(3, 5)}
                  for i in range(N)]
        assert self.H == cfg.K and all(len(s) == 5 for s in self.H)
        assert len(shell) == 3 and all(Q(54, 100) <= p < CAP for p in shell)
        starts = {self.center[0, j]: p for j, p in zip((4, 8, 12), shell)}
        self.squares = [s for s in combinations(range(N), 4)
                        if all(len(self.H[i].intersection(s)) == 2 for i in s)]
        assert len(self.squares) == 6 and len(set().union(*self.squares)) == N
        self.diags = []
        self.sides = set()
        self.F = [v.copy() for v in self.H]
        for s in self.squares:
            q = []
            for i, j in combinations(s, 2):
                if j in self.H[i]:
                    self.sides.add((i, j))
                else:
                    q.append((i, j))
                    self.F[i].add(j)
                    self.F[j].add(i)
            assert len(q) == 2
            self.diags.append(q)
        self.diagonal = set().union(*self.diags)
        assert self.F == cfg.F
        if band:
            assert len(band) == 2 and Q(-356, 1000) <= band[0] < MIN_EDGE < Q(542, 1000) < band[1] <= CAP
        self.labels = {}
        classes = {self.center[0, j]: j for j in (1, 4, 8, 9, 12, 13, 14)}
        self.limits = {}
        for e in self.pairs:
            i, j = e
            tau = self.center[e]
            assert abs(tau - rat(Fraction(cfg.dot(cfg.X[i], cfg.X[j]), cfg.dot(seed, seed)))) + Q(6, 10**30) < Q(1, 10**12)
            if tau in classes:
                self.labels[e] = classes[tau]
            if j in self.H[i]:
                lo, hi = starts[tau], CAP
            else:
                lo = Q(-1)
                common = self.H[i] & self.H[j]
                m = len(common)
                if m:
                    total = sum(starts[self.center[key(h, r)]] for h in common for r in e)
                    lo = total**2 / (2*m*(1+(m-1)*CAP)) - 1
                if e in self.diagonal:
                    hi = CAP
                    if band:
                        lo, hi = max(lo, band[0]), min(hi, band[1])
                else:
                    hi = [Q(251, 1000), Q(486, 1000), Q(516, 1000)][min(2, len(self.F[i] & self.F[j]))]
            self.limits[e] = lo, hi
        assert Counter(self.labels.values()) == {1:12, 4:24, 8:12, 9:24, 12:24, 13:24, 14:24}
        assert self.diagonal == {e for e, j in self.labels.items() if j == 1}
        assert self.sides == {e for e, j in self.labels.items() if j == 4}
        self.check_counts()

    def check_counts(self):
        for ds in product(*self.diags):
            D = [row.copy() for row in self.H]
            for i, j in ds:
                D[i].add(j)
                D[j].add(i)
            for tag in (9, 13, 14):
                m = int(tag != 13)
                assert Counter(len(D[i] & D[j]) for (i, j), c in self.labels.items() if c == tag) == {m:12, m+1:12}
                if tag == 13:
                    for (i, j), c in self.labels.items():
                        if c == tag:
                            assert all(h in self.H[i] | self.H[j] for h in D[i] & D[j])

    def intervals(self, e):
        lo, hi = self.limits[e]
        label = self.labels[e]
        if label == 1:
            return [(lo, Q(509,1000)), (Q(54,100), hi),
                    (lo, Q(516,1000)), (Q(54,100), Q(542,1000)),
                    (lo, Q(521,1000)), (MIN_EDGE, Q(54,100))]
        if label == 13:
            return [(lo, Q(251,1000)), (Q(-546,1000), hi)]
        if label in (9, 14):
            return [(lo, Q(486,1000)), (lo, hi)]
        split = Q(3,5) if lo < Q(3,5) else (lo+hi)/2
        return [(lo, split), (split, hi)]


def square_polynomials(domain, data, symbolic):
    """Expand the star forms in 3 variables. Optionally compare 6-variable coefficients."""
    support = domain.intervals((0,1))
    side = coordinates(domain.limits[0,4])
    J = [(coordinates(d), side, side) for d in support]
    stars = [C.constant(0) for _ in J]
    used = set()
    ring = fmpq_mpoly_ctx.get(["ac", "bd", "ab", "bc", "cd", "da"])
    axes6 = ring.gens()
    # Corner coordinate order is diagonal first, then its links to the corner.
    # Label the vertices A,C,B,D by 0,1,2,3 for the direct six-variable check.
    edges = [(0,1),(2,3),(0,2),(2,1),(1,3),(3,0)]
    offsets = {key(i,j): n for n,(i,j) in enumerate(edges)}
    cases = [[(0,2,3), (0,4,5)], [(1,5,2), (1,3,4)]]
    checked = 0
    for r in range(6):
        s = r ^ 1
        assert support[r][1] > 0 and -support[r][1] <= support[r][0]
        mappings = [J[r][0], J[s][0]] + [side]*4
        products = [p[0]+p[1]*u for p,u in zip(mappings, axes6)]

        def dot(i, j):
            return ring.constant(1) if i == j else products[offsets[key(i,j)]]

        def push(matrix, i, j, terms, expected):
            for role, p in terms:
                stars[role] += (1 if i == j else 2)*matrix[i][j]*p
            if symbolic:
                # The same entry contributes at two corners of each assigned role.
                actual = sum(p.compose(*(axes6[h] for h in corner))
                             for role,p in terms for corner in cases[int(role == s)])
                assert actual == expected and actual.total_degree() <= 10

        for k in range(6):
            slots = [(j,p) for j in range(3) for p in range(6-k) if k or p or j == 0]
            name = f"root{r}_{k}"
            used.add(name)
            M = gram(data["stars"][name], len(slots))
            for j,(b,d) in enumerate(slots):
                for i,(a,c) in enumerate(slots[:j+1]):
                    if a == 1 and b == 2:
                        role, left, right = s, 2, 1
                    else:
                        role, left, right = r, a, b
                    coords = [mon(t,h) for h,t in enumerate(J[role])]
                    u, v = coords[left], coords[right]
                    w = one if a == b else coords[3-left-right]
                    p = CHEB[left][c]*CHEB[right][d]*real_power(k,u,v,w)
                    direct = 0
                    if symbolic:
                        # Independent construction at A,C via the two-term cosine recurrence.
                        for h, rays in [(0,(1,2,3)),(1,(0,3,2))]:
                            x,y = rays[a], rays[b]
                            t0, t1 = dot(h,x), dot(h,y)
                            z = dot(x,y) - t0*t1
                            weight = (1-t0*t0)*(1-t1*t1)
                            g0,g1 = 1,z
                            for _ in range(k):
                                g0,g1 = g1, 2*z*g1-weight*g0
                            tx = univar(T[c],axes6[offsets[key(h,x)]])
                            ty = univar(T[d],axes6[offsets[key(h,y)]])
                            direct += g0*tx*ty
                    push(M,i,j,[(role,p)],direct)
                    checked += 1
        for proj in ((0,1) if r%2==0 else (1,)):
            name = f"project{r}_{proj}"
            used.add(name)
            M = gram(data["stars"][name],2)
            t = Q(proj)/(1+support[r][1])
            u,v = 1+mon(J[r][0],0), 1+mon(J[s][0],0)
            w = mon(side,1)+mon(side,2)
            terms = {(0,0):[(r,u-t*u*u)], (1,1):[(s,v-t*w*w)],
                     (0,1):[(r,w*HALF-t*u*w),(s,w*HALF)]}
            for (i,j), parts in terms.items():
                direct = sum(dot(a,b)-t*sum(dot(p,a)*dot(p,b) for p in (0,1))
                             for a in edges[i] for b in edges[j])
                push(M,i,j,parts,direct)
                checked += 1
    assert used==set(data["stars"]) and len(used)==45 and checked==2463
    if symbolic:
        print(f"Verified {checked} entries of the 45 star matrices in six independent variables.")
    return J,stars


class Cuts:
    """Import the supplementary lemmas, but bypass their solvers and triple adapter."""

    def __init__(self, domain, data, symbolic):
        import forcepoly
        import forcecond
        import forcecenter
        self.pl, self.fc, self.fr = forcepoly, forcecond, forcecenter
        self.domain = domain
        self.symbolic = symbolic
        limits = {e:tuple(Fraction(int(x.numerator),int(x.denominator)) for x in interval)
                  for e,interval in domain.limits.items()}
        forcepoly.domain(limits)
        self.constant = Q(0)
        self.fixed = C.constant(0)
        self.varying = []
        self.solid = import_module("solid")
        self.solid2 = import_module("solid2")
        self.forces = {}
        self.targets = {k:[] for k in range(1,24)}
        for name, value in data["cuts"]:
            lam = rat(value)
            assert lam>=0
            if name in ("solid","solid2"):
                obj = getattr(self,name)
                self.varying.append((lam,obj))
            elif name.startswith(("force","cond","centered")):
                if name.startswith("force") and name[5:].isdigit():
                    idx = int(name[5:])
                    assert 1 <= idx <= 46
                    obj = forcepoly.source(idx)
                    k = (idx-1)%23+1
                    self.targets[k].append((name,forcepoly.sign[k]*(1 if idx<=23 else -1),0))
                elif name.startswith("cond"):
                    idx = int(name[4:])
                    obj = forcecond.source(idx)
                    self.targets[1].append((name,1 if idx%2 else -1,idx//2))
                elif name.startswith("centered"):
                    idx = int(name[8:])
                    assert 0<=idx<len(forcecenter.sets)
                    obj = forcecenter.source(idx)
                    for k in forcecenter.sets[idx]:
                        self.targets[k].append((name,1,1))
                else:
                    raise ValueError(f"Unsupported force variant {name}")
                assert name not in self.forces and obj.CONSTANT==0
                self.forces[name] = (lam,obj)
            else:
                if name.startswith("tri"):
                    obj=import_module("triform").source(name)
                elif name.startswith(("mix","min")):
                    obj=import_module("mixed").source(name)
                else:
                    assert name in {"moment1","moment2","moment3","centroid","channel7","quartic7"}
                    obj=import_module(name)
                self.fixed += lam*raw(obj.rows((0,1,2)))
            self.constant += lam*rat(obj.CONSTANT)
        self.force_checks = 0
        print(f"Supplementary inequalities {len(data['cuts'])} including {len(self.forces)} force cuts.")

    @lru_cache(None)
    def directed(self, kind, r, m, ua, va, a, b):
        """One directed force term with u on ij and v on the test direction ik."""
        pl,fc,fr = self.pl,self.fc,self.fr
        u,v,w = AXIS[ua],AXIS[va],AXIS[3-ua-va]
        la,ha = pl.limits[a]
        lb,hb = pl.limits[b]
        ca,cb = pl.cent[a],pl.cent[b]
        if kind == "force":
            P,D = pl.certified(ca,la,ha)
            F,H = pl.certified(cb,lb,hb)
            diag = r*(1-v*v)*univar(R(list(map(rat,F))),v)+univar(R(list(map(rat,H))),v)
            multiplier, allowance = r,1
        elif kind == "cond":
            assert cb==pl.cent[0,1] and (lb,hb)==pl.limits[0,1]
            P,D = fc.other(m,ca,la,ha)
            _,H = fc.endpoint(m,r)
            diag = univar(R(list(map(rat,H))),v)
            multiplier = r*univar(T[m],(2*v-rat(lb+hb))/rat(hb-lb))
            allowance = 1
        else:
            assert cb!=pl.cent[0,1]
            P,D = fr.fit(ca,la,ha)
            F,H = fr.fit(cb,lb,hb)
            scale=rat(max(hb-cb,cb-lb))
            multiplier=(v-rat(cb))/scale
            allowance=1
            if ca==pl.cent[0,1]:
                d=Q(8,100) if cb>Fraction(".6") else Q(25,100)
                allowance=((v-rat(cb))**2+d*d)/(2*d*scale)
            diag=multiplier*(1-v*v)*univar(R(list(map(rat,F))),v)+univar(R(list(map(rat,H))),v)
        return (multiplier*(w-u*v)*univar(R(list(map(rat,P))),u)+
                allowance*univar(R(list(map(rat,D))),u)+diag/22)

    def evaluate(self,t,edges):
        result = self.fixed + sum((a*raw(mod.rows(t)) for a,mod in self.varying),C.constant(0))
        direct = {}
        for i,j,k in permutations(t):
            phi=self.domain.to[i]
            a,b=key(i,j),key(i,k)
            for name,r,m in self.targets[phi.index(k)]:
                kind="force" if name.startswith("force") else ("cond" if name.startswith("cond") else "centered")
                p=self.directed(kind,r,m,edges.index(a),edges.index(b),a,b)
                direct[name]=direct.get(name,0)+p
        if self.symbolic:
            for name,(_,mod) in self.forces.items():
                assert direct.get(name,0)==raw(mod.rows(t)),(t,name)
                self.force_checks+=1
        for name,p in direct.items():
            result+=self.forces[name][0]*p
        assert result.total_degree()<=10
        return result


class Replay:
    """Construct the full polynomials from the compressed integer factors."""

    def __init__(self, domain, cert, data, symbolic):
        self.domain = domain
        assert cert["format"]=="N16-typed-cert-1"
        assert cert["class_sizes"]==[1]*N and cert["N"]==N
        assert cert["perms"]==domain.perms
        assert data["active"] and rat(data["low_edge"])==Q(3,5)
        assert not data.get("prices") and not rat(data["lambda"]) and not data.get("clip")
        self.ratios=[([Q(i,1000) for i in v],rat(c)) for v,c in data["ratios"]]
        assert all(len(v)==3 and min(v)>0 and c>=0 for v,c in self.ratios)
        self.roles=data["roles"]
        self.pairs={}
        for p in domain.perms:
            for v in cert["pairs"]:
                e=key(p[v["a"]],p[v["b"]])
                if e in self.pairs:
                    continue
                interval=rat(v["lo"]),rat(v["hi"])
                assert domain.limits[e]==interval,(e,interval,domain.limits[e])
                values={}
                for j,row in v["shares"].items():
                    endpoint=p[int(j)]
                    assert endpoint not in e
                    values[endpoint]=sum((x*T[n] for n,x in enumerate(row["c"])),ZERO)/2**row["e"]
                self.pairs[e]=(v,values,coordinates(interval))
        assert set(self.pairs)==set(domain.pairs)
        errors=Q(0)
        self.penalty=-rat(cert["pairs"][0]["extra"][2])
        assert self.penalty>0
        for e,(v,_,_) in self.pairs.items():
            a,b,c=map(rat,v["extra"])
            tau=-b/(2*c)
            assert c==-self.penalty and a==c*tau*tau
            errors+=(abs(tau-domain.center[e])+Q(1,10**12))**2
        assert errors<Q(1,10**18)
        self.prepare_roots(cert)
        self.zonal={v["n"]:gram(v["V"],24) for v in cert["zonal"]}
        assert len(self.zonal)==len(cert["zonal"]) and 1<=min(self.zonal)<=max(self.zonal)<=12
        self.ztrace=sum(A[i][i] for A in self.zonal.values() for i in range(N))
        self.ordinary_sos=self.expand_squares(cert["triples"])
        self.cuts=Cuts(domain,data,symbolic)
        self.prepare_corners(data,symbolic)

    def prepare_roots(self,cert):
        self.root={}
        self.diag={}
        self.rho=Q(0)
        assert sorted((v["a"],v["k"]) for v in cert["roots"])==[(0,k) for k in range(6)]
        for v in cert["roots"]:
            k=v["k"]
            feat=v["feats"]
            A=gram(v["Y"],len(feat))
            if k==0:
                assert feat.count(["g"])==1
                g=feat.index(["g"])
                self.rho+=24*A[g][g]
            else:
                assert ["g"] not in feat
            parts={}
            for j in range(1,N):
                # The g coordinate is present both in each direction and as a separate shift.
                parts[j]=[(idx,0 if w==["g"] else w[1]) for idx,w in enumerate(feat)
                          if w==["g"] or w[0]==j]
                D=sum((T[a]*T[b]*A[x][y] for x,a in parts[j] for y,b in parts[j]),ZERO)
                if k==0:
                    D+=2*sum((T[a]*A[g][x] for x,a in parts[j]),ZERO)
                self.diag[k,j]=D
            for j,h in permutations(range(1,N),2):
                self.root[k,j,h]=sum((CHEB[0][a]*CHEB[1][b]*A[x][y]
                                      for x,a in parts[j] for y,b in parts[h]),C.constant(0))

    def weight(self,t,vals,name):
        if name=="one":
            return one
        u,v,w=vals
        det=1+2*u*v*w-u*u-v*v-w*w
        if name=="det":
            return det
        if name!="cut0":
            assert name in {"lo0","lo1","lo2","hi0","hi1","hi2"}
            return 1+(1 if name.startswith("lo") else -1)*AXIS[int(name[2])]
        es=list(combinations(t,2))
        hits=[j in self.domain.H[i] for i,j in es]
        if all(hits):
            return Q(184,625)*det-Q(882,625)*(1-u)*(1-v)*(1-w)
        assert sum(hits)==2
        pos=hits.index(False)
        u,v=[vals[k] for k in range(3) if k!=pos]
        w=vals[pos]
        i,j=es[pos]
        if j in self.domain.F[i]:
            return Q(905,2000)*(2-u*u-v*v)+w-u*v
        return Q(15,200)*(2-u*u-v*v)+u*v-w

    def sq_sum(self,t,vals,blocks):
        total=C.constant(0)
        for b in blocks:
            assert 0<=b["deg"]<=5
            total+=squares(b["U"],basis(b["deg"]))*self.weight(t,vals,b["w"])
        assert total.total_degree()<=10
        return total

    def expand_squares(self,records):
        # Expand before permuting, so the resulting factors need no index rearrangement.
        representatives={}
        for rec in records:
            t=tuple(rec["t"])
            vals=[mon(self.pairs[e][2],i) for i,e in enumerate(combinations(t,2))]
            representatives[t]=self.sq_sum(t,vals,rec["blocks"])
        actual={}
        for p in self.domain.perms:
            for t,poly in representatives.items():
                image=tuple(p[i] for i in t)
                tri=tuple(sorted(image))
                if tri in actual:
                    continue
                es=list(combinations(tri,2))
                chain=[AXIS[es.index(key(i,j))] for i,j in combinations(image,2)]
                actual[tri]=poly.compose(*chain)
        return actual

    def prepare_corners(self,data,symbolic):
        self.corners={}
        self.diagonal={e:[ZERO for _ in range(6)] for e in self.domain.diagonal}
        self.side={e:[] for e in self.domain.sides}
        for p in self.domain.perms:
            q=(p[0],p[1],p[4])
            es=[key(i,j) for i,j in combinations(q,2)]
            assert set(es[1:])<=set(self.side) and es[0] in self.diagonal
            self.corners[tuple(sorted(q))]=es
        assert len(self.corners)==24
        assert all(self.domain.limits[e]==self.domain.limits[0,4] for e in self.side)
        assert all(self.domain.limits[e]==self.domain.limits[0,1] for e in self.diagonal)
        assert len(data["corners"])==len(data["same_area"])==6
        self.J,stars=square_polynomials(self.domain,data,symbolic)
        self.adjust=[]
        fixed=(0,1,4)
        weights=list(map(rat,data["same_area"]))
        assert min(weights)>=0
        for r,row in enumerate(self.J):
            ph=[mon(q0,idx) for idx,q0 in enumerate(row)]
            term=stars[r]+self.sq_sum(fixed,ph,data["corners"][r])
            term+=weights[r]*raw(self.cuts.solid.rows(fixed)).compose(*ph)
            term+=weights[r^1]*raw(self.cuts.solid2.rows(fixed)).compose(*ph)
            assert term.total_degree()<=10
            self.adjust.append(term)

    def cross(self,t,phys,es):
        out=C.constant(0)
        for i in t:
            j,h=[x for x in t if x!=i]
            a,b,c=[es.index(key(u,v)) for u,v in [(i,j),(i,h),(j,h)]]
            p0=self.domain.to[i]
            j0,h0=p0.index(j),p0.index(h)
            for k in range(6):
                qk=real_power(k,phys[a],phys[b],phys[c])
                out+=2*qk*self.root[k,j0,h0].compose(AXIS[a],AXIS[b],AXIS[c])
        return out

    @staticmethod
    def separate(poly):
        single=[ZERO for _ in range(3)]
        pure=C.constant(0)
        for e,v in poly.terms():
            if sum(int(k)>0 for k in e)!=1:
                continue
            pos=next(i for i,j in enumerate(e) if j>0)
            single[pos]+=v*(X**int(e[pos]))
            pure+=v*(AXIS[pos]**int(e[pos]))
        single[0]+=lower(poly-pure)
        return single

    def triangles(self):
        ordinary=Q(0)
        losses=Q(0)
        for t in combinations(range(N),3):
            es=list(combinations(t,2))
            u=[mon(self.pairs[e][2],i) for i,e in enumerate(es)]
            adds=self.cuts.evaluate(t,es)
            shares=sum((mon(self.pairs[e][1].get(t[2-i],ZERO),i)
                        for i,e in enumerate(es)),C.constant(0))
            residual=shares-self.cross(t,u,es)-self.ordinary_sos.get(t,0)-adds.compose(*u)
            assert residual.total_degree()<=10
            if t not in self.corners:
                bound=lower(residual)
                ordinary+=bound
                # Recover the constant separately to report the uncancelled tail.
                center=sum(v*math.prod(Q(math.comb(int(j),int(j)//2),2**int(j)) for j in e)
                           for e,v in residual.terms() if all(not int(j)%2 for j in e))
                losses+=center-bound
                continue
            edges=self.corners[t]
            e=edges[0]
            A,B=[],[]
            for r in range(6):
                normalized=(self.J[r][0]-self.pairs[e][2][0])/self.pairs[e][2][1]
                new=[mon(normalized,0),AXIS[1],AXIS[2]]
                coord=[new[edges.index(k)] for k in es]
                diag,a,b=self.separate(residual.compose(*coord)-self.adjust[r])
                self.diagonal[e][r]+=diag((X-normalized[0])/normalized[1])
                A.append(a)
                B.append(b)
            self.side[edges[1]].append((e,A))
            self.side[edges[2]].append((e,B))
        for e,rows in list(self.side.items()):
            (d1,A),(d2,B)=rows
            assert not set(d1)&set(d2) and set(e)<=set(d1+d2)
            v=[A[i]+B[i^1] for i in range(6)]
            self.side[e]=v[0]+min(lower(row-v[0]) for row in v)
        if self.cuts.symbolic:
            assert self.cuts.force_checks==len(self.cuts.forces)*2024
            print(f"Verified {self.cuts.force_checks} force polynomials by directed expansion.")
        print("Triangles checked 2024, including 24 corners in six roles each.")
        print("Ordinary triangle tail <=",decimal(losses,16,True))
        return ordinary,losses


    @staticmethod
    def credit(item,poly,bounds=None,role=None):
        """Rebuild the signed chord inequality. The product coordinate stays fixed."""
        v,_,linear=item
        if bounds is None:
            low,high=rat(v["s0"]),rat(v["s1"])
            a,b=rat(v["lo"]),rat(v["hi"])
            factors=v["minor"]
        else:
            a,b=bounds
            assert -1<=a<b<1
            low=Q(math.isqrt(int((2-2*b)*4**60)),2**60)
            high=Q(1+math.isqrt(int((2-2*a)*4**60)),2**60)
            factors=dict(zip(("lo","hi"),role,strict=True))
        assert 0<low<high and low*low<=2-2*b and high*high>=2-2*a
        s=R([(low+high)/2,(high-low)/2])
        x=(1-s*s*HALF-linear[0])/linear[1]
        result=R([1])-s*poly(x)
        for k,matrix in factors.items():
            assert k in ("lo","hi") and len(matrix["m"])<=13
            sig=squares(matrix,T[:len(matrix["m"])])
            result-=(1+(1 if k=="lo" else -1)*X)*sig
        c=result[0]/s[0] if bounds is not None else Q(0)
        residual=result-c*s
        assert residual.degree()<=25
        return c+min(0,lower(residual))/low

    def pair_bounds(self):
        credits={}
        ordinary=Q(0)
        for e,(v,sh,t) in self.pairs.items():
            i,j=e
            f=sum(sh.values(),ZERO)-R(list(map(rat,v["extra"])))(t)
            for a,b in [(i,j),(j,i)]:
                rel=self.domain.to[a].index(b)
                for k in range(6):
                    f+=(1-t*t)**k*self.diag[k,rel]
            for k,mat in self.zonal.items():
                f+=2*mat[i][j]*R.legendre_p(k)(t)
            assert f.degree()<=12
            if e in self.side:
                f-=self.side[e]+sum(r for p,r in self.ratios)*t
            if e not in self.domain.labels:
                ordinary+=self.credit((v,sh,t),f)
                continue
            label=self.domain.labels[e]
            credits[e]=[]
            for k,(support,blocks) in enumerate(zip(self.domain.intervals(e),
                                                    self.roles[str(label)],strict=True)):
                f0=f
                if label==1:
                    f0-=self.diagonal[e][k]
                    r=sum(value*(rs[k//2] if k%2==0 else 1/rs[k//2]) for rs,value in self.ratios)
                    f0+=r*(1+t)
                credits[e].append(self.credit((v,sh,t),f0,support,blocks))
        assert set(credits)==set(self.domain.labels)
        # No mark or cardinality bonus for a low side or a high diagonal.
        bonus=sum(min(credits[e]) for e,c in self.domain.labels.items() if c in (4,8,12))
        for e,f in self.domain.diags:
            bonus+=min(credits[e][k]+credits[f][k^1] for k in range(6))
        for t in (9,13,14):
            rows=[credits[e] for e,c in self.domain.labels.items() if c==t]
            rows.sort(key=lambda p:p[0]-p[1])
            assert len(rows)==24
            bonus+=sum(a for a,b in rows[:12])+sum(b for a,b in rows[12:])
        print("Pairs checked 276, including",len(credits),"with signed role credits.")
        print("Signed role credit >=",decimal(bonus,18))
        print("Ordinary pair loss <=",decimal(-ordinary,16,up=True))
        return ordinary,bonus

    def run(self,expected):
        total,tail=self.triangles()
        plain,bonus=self.pair_bounds()
        bound=total+plain+bonus-self.rho-self.ztrace-self.cuts.constant
        print("Squared penalty",self.penalty)
        print("Energy minus penalty >=",decimal(bound,18))
        if expected is not None:
            places=len(expected.split(".")[1])
            assert decimal(bound,places)==expected
            print("The requested decimal floor agrees.")
        margin=bound-U+self.penalty*(Q(104,100)-Q(1,10**9))**2
        print("Stationary threshold margin >=",decimal(margin,18))
        if margin<=0:
            raise SystemExit("The derived bound does not imply the stationary theorem.")
        if bound>U:
            print("PASS. Energy ceiling excluded on the supplied domain.")
        else:
            err=math.isqrt(int((U-bound)*10**24/self.penalty))+1+1000
            print("Unordered Gram error below",decimal(Q(err,10**12),12))
            print("PASS. The supplied hypotheses imply the stationary theorem.")


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("folder",nargs="?",type=Path,default=Path(__file__).resolve().parents[2]/"Certificates",
                        help="Package root or directory containing the labelled modules.")
    parser.add_argument("--certificate",type=Path,default=Path("final24.xz"),
                        help="Absolute file or path relative to the labelled directory.")
    parser.add_argument("--split",type=Path,help="Override matching .split.json path.")
    parser.add_argument("--shell",help="Require these three side thresholds, e.g. .60,.57,.57.")
    parser.add_argument("--band",help="Require a diagonal band, e.g. .10,.74.")
    parser.add_argument("--expect",help="Require a specified decimal floor of the energy bound.")
    parser.add_argument("--skip-symbolic",action="store_true",
                        help="Skip the auxiliary force and star polynomial identity checks.")
    args=parser.parse_args()
    folder=args.folder.resolve()
    if (folder/"labelled"/"config.py").is_file():
        folder=folder/"labelled"
    assert (folder/"config.py").is_file()
    sys.path.insert(0,str(folder))
    import config
    filename=folder/args.certificate
    if filename.suffix!=".xz":
        filename=filename.with_suffix(".xz")
    split=folder/args.split if args.split else filename.with_suffix(".split.json")
    print("Independent terminal audit. Stationary d54, all roles, corner angle at most 2.68.")
    for p in (filename,split):
        print(p.name,"SHA-256",hashlib.sha256(p.read_bytes()).hexdigest())
    data=json.loads(split.read_bytes())
    with lzma.open(filename,"rt") as f:
        cert=json.load(f)
    shell,band=norm_box(data["shell"]),norm_box(data.get("band"))
    if args.shell:
        assert shell==norm_box(args.shell),"shell does not match the witness"
    if args.band:
        assert band==norm_box(args.band),"band does not match the witness"
    print("Assumed side shell",data["shell"],"and diagonal band",data.get("band") or "none")
    domain=Domains(config,shell,band)
    Replay(domain,cert,data,not args.skip_symbolic).run(args.expect)


if __name__=="__main__":
    main()


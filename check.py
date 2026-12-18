"""Exact checks for arXiv:2612.26590v1. Run with Python, NumPy and SymPy.
No source code from the preprint is needed. The rate table uses logarithms.
"""
import itertools
from fractions import Fraction as F
from math import ceil, log2, comb
import numpy as np
import sympy as s

def eq(x,y):
    np.testing.assert_array_equal(x,y)

def pt(x,d):
    return x.reshape(d,d,d,d).transpose(0,3,2,1).reshape(d*d,d*d)

def perm(L):
    U=np.zeros((64,64),dtype=np.int64)
    for a,b in itertools.product(range(8),repeat=2):
        t=L(a^b)
        U[8*(a^t)+(b^t),8*a+b]=1
    return U

# Big endian bits. Separately construct the permutation and the local
# measurement observable, with paired ordering A1 B1 A2 B2 A3 B3.
S=perm(lambda z:z>>1)
T=perm(lambda z:(z&1)<<2)
I=np.eye(64,dtype=np.int64)
J=np.eye(4,dtype=np.int64)
X=np.array([[0,1],[1,0]],dtype=np.int64)
Z=np.diag([1,-1])
XX=np.kron(X,X)
ZZ=np.kron(Z,Z)
def interleave(A,B,C):
    return np.kron(A,np.kron(B,C)).reshape((2,)*12).transpose(
        0,2,4,1,3,5,6,8,10,7,9,11).reshape(64,64)

def parity(op,r):
    return J+(-1)**r*op  # twice a projector

Sm=0
Tm=0
for u in range(2):
    Tm=Tm+interleave(XX if u else J,J,parity(ZZ,u))
    for r in range(2):
        mid=(XX if u else J)@(ZZ if r else J)
        Sm=Sm+interleave(parity(ZZ,u),mid,parity(XX,r))
eq(Sm,4*S)
eq(Tm,2*T)
eq(S@T,T@S)
for M in [S,T]:
    eq(M,M.T)
    eq(M@M,I)
    eq(pt(M,8)@pt(M,8),I)
W=S@T
eq(W,perm(lambda z:(z>>1)^((z&1)<<2)))
R=pt(W,8)
Q=R.T@R
# Q>=0. Q^2=4Q implies |R|=Q/2 by uniqueness of the PSD square root.
eq(Q@Q,4*Q)
assert np.trace(Q)==64
eq(pt(Q,8).T@pt(Q,8),4*I)
print("B1-B3: both local readouts, commutation, PT unitaries and both absolute-value tests passed")
print("PT(product): rank 16, nonzero singular value 2, trace norm 32")

# Single Bell label group k=1, and all its subsets of row and column signs.
bells=[]
for U in [np.eye(2,dtype=int),X,Z,X@Z]:
    u=U.reshape(4)
    P=np.outer(u,u)
    eq(pt(P,2)@pt(P,2),J)
    bells.append(P)
eq(sum(bells),2*J)
# Count exact joint multiplicities by independent integer traces for each block.
mult={}
for u,r in itertools.product(range(2),repeat=2):
    M=(I+(-1)**u*S)@(I+(-1)**r*T)
    eq(M@M,4*M)
    assert np.trace(M)%4==0
    mult[u,r]=int(np.trace(M)//4)
assert sum(mult.values())==64
for a,b in itertools.product(range(4),repeat=2):
    counts=np.zeros((4,4),dtype=int)
    for (u,r),n in mult.items():
        for j,l in itertools.product(range(4),repeat=2):
            counts[j^(u*a),l^(r*b)]+=n
    eq(counts,64*np.ones((4,4),dtype=int))
print("B4-B5: Bell basis, sign multiplicities",mult,"and all 16 one-block k=1 encoder pairs passed")

# Scalar cancellation for every possible cell, directly in probabilities.
for q in (4,16,64):
    for row,col in itertools.product((0,1),repeat=2):
        assert F(row+col)-q*row*col==F(1,q)-q*(row-F(1,q))*(col-F(1,q))
print("Eq. 12: row/column/intersection cancellation passed")

d=s.Symbol('d',positive=True)
u=s.Matrix([s.sqrt(2),1])/s.sqrt(3)
v=s.Matrix([1,-s.sqrt(2)])/s.sqrt(3)
U=u*u.T
V=v*v.T
A=U-2*V
g=3*d**2+3*d+1
L=s.diag(1,g)
C=L-V
assert U+V==s.eye(2) and U*V==s.zeros(2)
assert A==s.Matrix([[0,s.sqrt(2)],[s.sqrt(2),-1]])
assert [s.expand((C+sign*d*A).det()) for sign in [1,-1]]==[0,4*d]
# Expand the two-factor certificate with noncommutative right factors.
H,B,P=s.symbols('H B P',commutative=False)
for sign in [1,-1]:
    rhs=V*(H+sign*B)
    for nu in [1,-1]:
        rhs+=(C+nu*d*A)*(H+sign*nu*P/d)/2
    assert (rhs-L*H-sign*(V*B+A*P)).applyfunc(s.expand)==s.zeros(2)
print("A1-A2: symbolic determinants 0 and 4d, both operator decompositions passed")

for n in (1,2,3,8,27,64,125,216,1000):
    # floor(n/3 + n^(2/3)) without floating-point rounding
    ell=max(i for i in range(2*n+1) if (3*i-n)**3<=27*n*n)
    beta=sum(comb(n,i)*2**(n-i) for i in range(min(n,ell)+1))
    assert 0<beta<=3**n
    if n in (27,125,1000):
        print("A3: n=%d ell=%d truncation error bound %.6g"%(n,ell,float(2*(1-F(beta,3**n)))))
for theta in (F(1,4),F(1,10),F(1,32)):
    assert theta*(5-6/theta)+(1-theta)*5==-1
assert 7**32*64<8**32
print("A6 and B7: exponents and (7/8)^32 < 2^-6 passed")

def encoder(k,theta):
    # Deterministic independent construction by conditional expectations.
    # weights are 2^(steps-w); candidates can omit zero columns by monotonicity.
    d=2**k
    q=d*d
    m=ceil(32*k/theta)
    parity=[None]+[[u for u in range(1,q) if
                           (u&a).bit_count()%2] for a in range(1,q)]
    w=[[1]*q for _ in range(q)]
    choices=[]
    for j in range(m):
        old=sum(sum(row[1:]) for row in w[1:])
        _,a,b=max((sum(w[u][v] for u in parity[a] for v in parity[b]),a,b)
            for a in range(1,q) for b in range(1,q))
        choices.append((a,b))
        for u in range(1,q):
            for v in range(1,q):
                if not ((u&a).bit_count()%2 and (v&b).bit_count()%2):
                    w[u][v]*=2
        new=sum(sum(row[1:]) for row in w[1:])
        assert 4*new<=7*old
    shared=[sum((u&a).bit_count()%2*((v&b).bit_count()%2) for a,b in choices)
        for u in range(1,q) for v in range(1,q)]
    assert new==sum(2**(m-x) for x in shared)
    assert (6/theta).denominator==1
    assert F(d*new,2**m)<=F(d)**(5-int(6/theta))
    print("Deterministic B7 instance: k=%d theta=%s m=%d minimum shared sites=%d"%(k,theta,m,min(shared)))
for k in (1,2):
    encoder(k,F(1,4))

for k in (8,16,32,64,128):
    d=2**k
    theta=F(1,10)
    bound=(log2(3*d*d+3*d+1)/3+log2(1+1/d))/float(1-theta)
    print("theta=1/10 k=%d m=%d U=%.6f guaranteed loss >= %.6f bits"%(k,ceil(32*k/theta),bound,k-bound))

# A finite signed truncation check, including normalization. We use arbitrary
# diagonal probability vectors, since the u,v blocks are diagonal in the flag.
# n=3 and cutoff=1 are deliberately atypical to leave visible tail mass.
def tensor_vec(a,b):
    return [x*y for x in a for y in b]
rho=[F(2,3),F(1,3)]
tau=[F(1,4),F(3,4)]
n=3
ell=1
bits=list(itertools.product((0,1),repeat=n))
mass=sum(F(2**(n-sum(b)),3**n) for b in bits if sum(b)<=ell)
weights=[]
for basis in bits:
    # Ratios v_0/u_0 = 1/sqrt(2), v_1/u_1 = -sqrt(2).
    # A common power 2^(-|basis|/2) can be pulled outside the sum.
    overlap=sum(F(2**(n-sum(b)),3**n)*(-2)**sum(i*j for i,j in zip(b,basis))
                for b in bits if sum(b)<=ell)
    weights.append(overlap**2/(2**sum(basis)*mass))
assert sum(weights)==1 and weights[0]==mass
blocks=[]
for basis in bits:
    block=[F(1)]
    for bit in basis:
        block=tensor_vec(block,[-x for x in tau] if bit else rho)
    blocks.append(block)
Ztilde=[sum(a*b[i] for a,b in zip(weights,blocks)) for i in range(2**n)]
assert sum(abs(x-y) for x,y in zip(Ztilde,blocks[0]))<=2*(1-mass)
print("A3: exact signed compression at n=3, ell=1 passed, b =",mass)

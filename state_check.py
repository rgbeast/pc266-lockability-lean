"""Exact state normalization and Eq. (12) check, k=m=1, every column pair.

The small m tests the algebra, not the asymptotic code length. Run without -O.
"""
from contextlib import redirect_stdout
from io import StringIO
from itertools import product
from pathlib import Path
from runpy import run_path
import numpy as np

if not __debug__:
    raise RuntimeError("Python assertions are required")
with redirect_stdout(StringIO()):
    data = run_path(str(Path(__file__).with_name("check.py")))
S, T, I, pt, bells = (data[key] for key in ("S", "T", "I", "pt", "bells"))
eq = np.testing.assert_array_equal
q, d, D = 4, 2, 4**2 * 64
N = q * D
U = range(q)

def chi(u, a):
    return (-1)**((u & a).bit_count())

def read(O, column, a, h):
    # Return twice the projector by direct enumeration of the measured sign.
    return sum((I + (-1)**b * O for b in (0, 1) if a ^ (column * b) == h),
               np.zeros_like(I))

# Following the affine label sum, the two independent derivations use
# the same four unnormalized Bell projectors d B_h.
Bt = [pt(B, d) for B in bells]
eq(sum(Bt), d * np.eye(q, dtype=np.int64))
K = {(0,0): I, (1,0): pt(S,8), (0,1): pt(T,8), (1,1): pt(S@T,8)}
count = 0
for c,e in product(U,repeat=2):
    # Each branch has scale 2dD, and tau has scale 4dD.
    tr0 = tr1 = tr_tau = 0
    for a,b in product(U,repeat=2):
        direct = np.zeros((256,256),dtype=np.int64)
        fourier = np.zeros_like(direct)
        for h in U:
            P2, R2 = read(S,c,a,h), read(T,e,b,h)
            joint4 = P2 @ R2
            eq(joint4, R2 @ P2)
            eq(joint4 @ joint4, 4 * joint4)
            tr0 += d * int(P2.trace())
            tr1 += d * int(R2.trace())
            tr_tau += q * d * int(joint4.trace())
            # d N times the partially transposed combination 2 rho - tau.
            aux = (q//2)*(P2 + R2) - (q*q//4)*joint4
            direct += np.kron(Bt[h],pt(aux,8))
            # d N times E by the signed character expansion.
            acc = np.zeros_like(I)
            for u,v in product(range(1,q),repeat=2):
                hits = (int(chi(u,c)<0), int(chi(v,e)<0))
                acc += chi(u,a^h)*chi(v,b^h)*K[hits]
            fourier += np.kron(Bt[h],acc)
        eq(direct + fourier, d*np.eye(256,dtype=np.int64))
        count += 1
    assert (tr0,tr1,tr_tau) == (2*d*D,2*d*D,4*d*D)
print(f"k=m=1: all 16 codes normalized; Eq. (12) passed on {count} register blocks of size 256")

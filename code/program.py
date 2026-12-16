"""Exact C3 check of the five-addition construction by coherent summation.

For each input pattern below, add the branch amplitudes over all b and w
first. Multiply the resulting 3-by-3 matrix by its adjoint before averaging.
Coefficients are represented in Z[omega] as pairs, omega^2 = -1 - omega.
No floating point arithmetic, no invocation of the counting checker.
"""
from fractions import Fraction as Q
from itertools import product
from records import record

F=range(3)
roots=((1,0),(0,1),(-1,-1))

def gram(t,labels,scalings,mu,nu):
    errors=[(s*a,b,s*c) for s,(a,b,c) in zip(scalings,labels)]
    mat=[[[0,0] for _ in F] for _ in F]
    for b,w in product(F,repeat=2):
        phase=0
        def add(i,u,v,x=0):
            nonlocal phase
            a,e,c=errors[i]
            phase+=u*a+v*e
            return (x+u*v+c)%3
        z=add(0,t,t,-2)
        if add(1,b,b,-b):continue
        if add(3,-1-b,z,add(2,w,w)):continue
        phi=phase
        for D in F:
            phase=phi
            out=add(4,1-2*b,D)
            A,B=roots[(phase+mu*b+nu*(D-(1-2*b)*out))%3]
            mat[out][D][0]+=A
            mat[out][D][1]+=B
    # Omit scalar 1/2 and a single unit phase, and return the full
    # unnormalized Gram matrix in column coordinates.
    g=[0]*18
    for row in mat:
        for i,(a,b) in enumerate(row):
            for j,(c,d) in enumerate(row):
                g[6*i+2*j]+=a*c-b*c+b*d
                g[6*i+2*j+1]+=a*d-b*c
    return g

def run():
    # Use both all-zero and nonzero first-two error patterns, all 32
    # third-coordinate masks, and both relative phases on the w gate.
    for t in F:
        for pattern in range(4):
            for mask in range(32):
                labels=[((pattern+(j%2))%3 if pattern else 0,
                         (2*j+1)%3 if pattern else 0,(mask>>j)&1) for j in range(5)]
                if pattern: labels[2]=(1,pattern%3,labels[2][2])
                g=[0]*18
                total=0
                for ss in product((-1,1),repeat=5):
                    for mu,nu in product(F,repeat=2):
                        x=gram(t,labels,ss,mu,nu)
                        for j,v in enumerate(x):g[j]+=v
                        total+=1
                assert all(g[j]==0 for j in range(18) if j not in (0,8,16))
                diag=[Q(g[j],4*total) for j in (0,8,16)]
                assert len(set(diag))==1 and 0<=diag[0]<=Q(1,2 if mask&2 else 1)
                if mask==0 and pattern==0:assert diag[0]==1
                yield [t,pattern,mask,total,diag[0],int(bool(mask&2))]
if __name__=="__main__":
    record("program","control phase_pattern shift_mask samples gram_diagonal second_gate_mark",run())

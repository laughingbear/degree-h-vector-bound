"""Exact checks for the four-group construction (lower bound for s_6). Python 3, no packages."""
from fractions import Fraction as Q
from itertools import combinations, product
from math import prod

def sign(x):
    return int(x > 0) - int(x < 0)

def det(*cols):
    """Integer determinant by expansion on the sparsest column."""
    if len(cols) == 1:
        return cols[0][0]
    j = min(range(len(cols)), key=lambda j: sum(v != 0 for v in cols[j]))
    return sum((-1)**(i+j) * x * det(*(c[:i]+c[i+1:]
               for k,c in enumerate(cols) if k != j))
               for i,x in enumerate(cols[j]) if x)

def unit(n, i):
    return tuple(int(i == j) for j in range(n))

# Lower bound. The columns are listed as rows, in order of group label.
A=[unit(6,i) for i in range(4)]
B=[(0,5,-1,-6,1,-3),(-4,0,5,5,1,-1),(6,-4,0,-5,1,0),(3,-2,-2,0,1,4)]
C=[(0,5,-6,6,-1,-1),(-5,0,5,-4,-1,-2),(5,0,0,3,-1,-3),(-3,1,-4,0,-1,2)]
D=[(4,-2,5,1,1,-5),(-4,-3,4,5,1,3),(-3,3,1,-3,-1,0),(-5,4,-4,-4,1,-2)]
E=[(1,2,3,2,-4,5),(3,0,-2,0,2,4),(0,1,2,-1,-1,2),(3,0,-3,4,-1,-3)]
U=(1,2,4,0,-3,4)

def table(cols, free):
    scores=[]
    for bits in product(range(2),repeat=len(free)):
        v=list(cols)
        for p,bit in zip(free,bits):
            v[p]=v[p][bit]
        d=det(*v)
        nums=[det(*v[:p],U,*v[p+1:]) for p in free]
        assert d!=0 and all(nums)
        scores.append((-1)**sum(bits)*sign(d) if all(d*x>0 for x in nums) else 0)
    return tuple(scores)

def lower():
    scores={}
    for triple in combinations(range(4),3):
        vals=table([w for i in triple for w in (A[i],(B[i],C[i]))],(1,3,5))
        print("distinct",triple,vals)
        scores[triple]=sum(vals)
        assert scores[triple]==(2 if 3 in triple else 0)
    for i in range(4):
        # Choose F as a signed unit vector for the homogeneous case.
        G=tuple(-v for v in C[i])
        F=next(f for k in range(6) for f in (unit(6,k),tuple(-v for v in unit(6,k)))
               if det(A[i],B[i],D[i],E[i],f,G)>0)
        print("group",i,"F =",F)
        scores[(i,i,i)]=1
        for j in range(4):
            if i==j:
                continue
            vals=table([A[i],B[i],D[i],(E[i],C[i]),A[j],(B[j],C[j])],(3,5))
            print("double",i,i,j,vals)
            # Nonzero D-coordinate in the mixed case. Also excludes two C's.
            for v in (B[j],C[j]):
                assert det(A[i],B[i],U,C[i],A[j],v)
            scores[tuple(sorted((i,i,j)))]=sum(vals)
            assert sum(vals)==1
    mass=[Q(1,5)]*3+[Q(2,5)]
    value=sum(prod(mass[i] for i in tri)*scores[tuple(sorted(tri))]
              for tri in product(range(4),repeat=3))
    assert value==Q(31,25)
    print("Lower bounds on E_3 and s_6:",value,value/8)

if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so all assertions are checked.")
    lower()

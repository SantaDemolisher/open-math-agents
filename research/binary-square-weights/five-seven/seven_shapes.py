"""Normalized support shapes, using the five possible four-point collisions."""
def sums(A):return {x+y for x in A for y in A}
shapes={(0,1,2,3),(0,1,2,4),(0,2,3,4)}
for m in (5,6,7):
 shapes={s+(x,) for s in shapes for x in range(s[-1]+1,2*s[-1]+1) if len(sums(s+(x,)))<=2*m}
 print(m,sorted(shapes))
assert shapes=={(0,1,2,3,4,5,6),(0,1,2,3,4,5,7),(0,2,3,4,5,6,7)}

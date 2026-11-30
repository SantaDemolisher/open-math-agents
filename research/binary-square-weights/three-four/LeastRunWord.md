# The least odd binary word at a prescribed weight and run count

For integers k≥r≥1 let m be the smallest odd positive integer having k ones in exactly r maximal runs. Write a=k−r+1 and C=(2·4^(r−1)+1)/3. Then m=C·2^a−1. Whenever k≥3r−2, its square has weight k if r is 0 or 1 modulo 3, and weight k−1 if r is 2 modulo 3. In particular, for two of the three classes of run counts this gives the exact minimum of the equal-weight solutions with those parameters.

Every admissible word needs at least k+r−1 places. At that length every internal gap is one zero. The lexicographically smallest choice puts one bit in each run above the bottom run, since ending an upper run earlier makes the next bit zero. The word is therefore (10) repeated r−1 times followed by a ones. Its value is C·2^a−1 by a geometric sum.

Let w denote binary weight. For 2^a≥2C, the disjoint expansion

    m² = (C²−1)·2^(2a) + (2^a−2C)·2^a + 1

gives w(m²)=a+w(C²−1)−w(C−1), by complementation in the middle block. The size hypothesis holds for a≥2r−1. We have w(C−1)=r−1, since C−1 is the sum of 2^j over the odd positions j=1,3,…,2r−3.

It remains to count w(C²−1). For r≥2 the binary expansion of 9(C²−1)=2^(4r−2)+2^(2r)−8 is one leading one, then 2r−2 zeros, then 2r−3 ones and three terminal zeros. Use ordinary binary long division by 9. Increasing r by three inserts six zeros just after the leading bit, and six ones just after the full zero block. An incoming remainder s returns to s through either six-bit block because 64≡1 and 63≡0 modulo 9. The added zero block enters with s=1, producing the six quotient bits for 7, of weight three. The added one block enters with s=2^(2r−2) mod 9 in {1,4,7}, producing the six quotient bits for 7(s+1) in {14,35,56}, each of weight three. Every other quotient bit is unchanged. Thus w(C²−1) increases by six when r increases by three. At r=2,3,4 the values are 1,4,6. At r=1 the value is zero. Hence w(C²−1)=2r−2−[r≡2 mod 3], proving the claim.

For exactly three runs, the minimum for every k≥7 is 11·2^(k−2)−1. At k=5 and k=6 the minima are 91 and 183. In each of these two cases the first candidate in lexicographic order fails, and the next one has its lower three run lengths (a,b,c) equal to (2,2,1) and (3,2,1), respectively. At k=3,4 the full three-run classification gives no solutions.

## The complete criterion, including short bottom runs

In fact the least admissible word has equal square weight **if and only if k≥3r−2 and r is 0 or 1 modulo 3**. In the omitted range its square always has strictly more ones than its root. The following division argument proves this for all run counts simultaneously.

Set H=2^a, t=a+2r−1 and assume a<2r−1. For a≥2 the numerator of the square is the sum of three disjoint blocks:

    9m² = 2^(2t) + (2H−6)·2^t + (H−3)².

Indeed t>2a. Holding a fixed and increasing r by three increases t by six, inserting six zeros in each of the two gaps. During division by 9 a block of six zeros with entering remainder s preserves the remainder and writes the six quotient bits for 7s. For each s=1,…,8 this has exactly three ones. Insert one block after the highest bit, where s=1. The other may be inserted immediately after the middle block, where s is nonzero because the remaining suffix has value (H−3)², coprime to 3, and the full numerator is divisible by 9. Thus the weight of the square increases by six while k increases by three. For a=1 use 9m²=(2^(2r−1)−1)·2^(2r+1)+1 instead. Increasing r by three inserts six initial ones (quotient block 7) and six zeros before the final one, where the incoming remainder is nonzero. The same increase follows. At a=1 the deficits w(m²)−k for r=2,3,4 are respectively 1,3,3.

It therefore suffices, for a≥2, to check g=2r−1−a in the range 1 to 6. For these cases keep g fixed and increase a by six, hence r by three. When a≥10, the unambiguous base-H digits of 9m², in decreasing order, are

    2^(2g),   2^(g+1)−1,   H−6·2^g,   H−6,   9.

The leading entry is a prefix of arbitrary bit length. Each other entry is padded to exactly a bits. This identity follows by expanding (2^g H²+H−3)². On increasing a by six, the four padded blocks acquire prefixes of six zeros, ones, ones and zeros respectively. Each insertion preserves its entering remainder mod 9. At the first zero block the remainder is nonzero, being 2^(2g) mod 9. At the last it is zero, because the entire suffix is the value 9. For a six-one insertion the quotient is 7(s+1), of weight three unless s=8. Before the first one insertion the prefix plus one is 2^(g+1)(2^(g−1)H+1), nonzero modulo 3 because g−1+a is even. Before the second one insertion the incoming remainder satisfies (s+1)H≡6 modulo 9, since the remainder after processing H−6 is zero. Thus s is not eight in either case. The four inserted blocks add 3+3+3+0=9 ones to the quotient. The input weight k also increases by nine. The deficit is therefore unchanged.

For transparency the finite base check below covers every a from 2 to 15 and each admissible g with 1≤g≤6. The induction in a reduces every larger a to one in [10,15]. Across all the base cases the least deficit is one.

```python
def deficit(a, r):
    C = (2 * 4**(r-1) + 1) // 3
    return ((C * 2**a - 1)**2).bit_count() - (a+r-1)

assert min(deficit(a, (a+g+1)//2)
           for a in range(2, 16) for g in range(1, 7)
           if (a+g) % 2 == 1) == 1
```

This excludes equality throughout the short-bottom-run regime. The case r=1 is already covered by the direct calculation.

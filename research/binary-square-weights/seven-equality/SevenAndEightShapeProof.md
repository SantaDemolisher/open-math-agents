# A cyclic sumset proof of the diameter bounds

Let S be a set of k distinct integers. Translate and divide by the gcd of the differences to arrange that its least element is 0, its greatest element is L, and its elements have gcd 1. Let B be its image in the cyclic group G of order L. The endpoints coincide on reduction, so B has b = k − 1 elements. Because S has gcd 1, B generates G.

Every residue of B+B has at least one representative in S+S. For each residue in B choose an element s of S in [0,L). Then s and s+L are distinct representatives in S+S. The residue zero has a third representative 2L. Thus

    |S+S| ≥ |B+B| + b + 1.

Let H be the stabilizer of B+B, let h = |H|, and let q count the H-cosets meeting B. Kneser's addition theorem in the finite abelian group G gives

    |B+B| ≥ 2|B+H| − |H| = (2q−1)h,     qh ≥ b.

For k = 7 and |S+S| ≤ 16, one has b = 6 and |B+B| ≤ 9. Thus h ≥ 2b − 9 = 3. If q = 1, then B lies in H since 0 belongs to B. Hence H = G and B+B = G, giving L ≤ 9. For q ≥ 2, the only possibility is q = 2 and h = 3. Then B fills both cosets meeting it. Write d = L/3. The two cosets are H and r+H, with 0 < r < d. Generation of G gives gcd(r,d)=1. In the interval [0,L], their lifts in S are exactly

    {0,d,2d,3d} and {r,r+d,r+2d}.

If L > 9, then d ≥ 4, so 0, r, and 2r are distinct modulo d. Adding these two progressions in the three possible pairings produces respectively 7, 6 and 5 elements in those three distinct residue classes, contradicting |S+S| ≤ 16. Consequently L ≤ 9 in all cases.

For k = 8 and |S+S| ≤ 19, one has b = 7 and |B+B| ≤ 11, so h ≥ 3. If q ≥ 2, the inequality (2q−1)h ≤ 11 forces q = 2 and h = 3, contradicting qh ≥ 7. Hence q = 1, B+B = G, and L ≤ 11.

For k = 7 and |S+S| = 17, the same proof gives |B+B| ≤ 10. If q = 1 then L ≤ 10. If q ≥ 2, the possibilities are (q,h) = (2,3) and (3,2). The first gives at least 18 lifts for L > 10 as above. For (3,2), B fills all three occupied cosets. In the interval [0,L], the coset containing zero has three lifts, and the other two cosets have two each. Kneser's lower bound gives |B+B| ≥ 10, so the six unordered pairings of cosets yield exactly five quotient residues. Each pairing yields an arithmetic progression with the common step L/2. Their individual lengths are 5, 4, 4, 3, 3, 3. Only one pair of these progressions lies in a common residue, and their overlap has at most four points because only one progression has length five. Thus |S+S| ≥ 22 − 4 = 18, again impossible. This proves L ≤ 10.

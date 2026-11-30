# Sharp square digit weight for seven-term positive polynomials

For a natural-coefficient polynomial let its weight be the sum of the binary digit weights of its coefficients. Among polynomials with seven nonzero terms, the minimum weight of the square is 17. SevenEquality17.md states and proves the complete four-template equality classification, with all degree and coefficient symmetries. SevenAPEqualityBudget.md supplies the exceptional-slot argument used in the progression case.

Run `python3 verify.py` from this directory. The replay uses the Python standard library. Use normal Python execution so that assertions are enabled. The final line reports that the minimum and all four equality templates were verified. PrefixCertificate.md and SevenSharp17.txt explain the lower-bound certificate. The affine and modular elimination steps used for rigidity are described in SevenEquality17.md.

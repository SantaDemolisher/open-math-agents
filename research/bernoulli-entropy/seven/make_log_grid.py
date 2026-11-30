"""Exact outward log intervals at consecutive multiples of 1/4096 in [1,2]."""
from fractions import Fraction
from four_bit_curvature import log_series
for j in range(4096,8193):
    a,b=log_series(Fraction(j,4096))
    print(j,a,b)

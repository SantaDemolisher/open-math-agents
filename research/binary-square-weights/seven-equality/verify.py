from verify_prefix_dag import analyze
from seven_standard import verify as lower_bound
import equality_four
import equality_two_rigid
import equality_hole_rigid
import equality_ap_budget
import equality_ap_nondyadic
import equality_dyadic_ap

if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Run Python with assertions enabled (omit -O and -OO).')
    analyze()
    lower_bound()
    equality_four.verify()
    equality_two_rigid.verify()
    equality_hole_rigid.verify()
    equality_ap_budget.verify()
    equality_ap_nondyadic.verify()
    equality_dyadic_ap.verify()
    print('Exact square-weight minimum 17 and all four equality templates verified.')

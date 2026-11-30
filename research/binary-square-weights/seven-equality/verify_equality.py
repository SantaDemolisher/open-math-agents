"""Replay all four support examples and all current coefficient-rigidity results."""
import equality_ap_budget
import equality_ap_nondyadic
import equality_four
import equality_two_rigid
import equality_hole_rigid
import equality_dyadic_ap

if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Run Python with assertions enabled (omit -O and -OO).')
    equality_four.verify()
    equality_two_rigid.verify()
    equality_hole_rigid.verify()
    equality_dyadic_ap.verify()
    equality_ap_budget.verify()
    equality_ap_nondyadic.verify()

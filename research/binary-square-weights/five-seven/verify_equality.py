"""Replay all four support examples and all current coefficient-rigidity results."""
import equality_four
import equality_two_rigid
import equality_hole_rigid
import equality_dyadic_ap

if __name__=='__main__':
    equality_four.verify()
    equality_two_rigid.verify()
    equality_hole_rigid.verify()
    equality_dyadic_ap.verify()

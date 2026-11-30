# Certified prefix of OEIS A261309

Below index **28,832,261,340,855,331,759,656,096,818,481,418,914,831,627,342**, the recurrence has exactly **47** zeros. For every zero index n > 2 in this range, 9n+8 is prime. The most recent zero is at 28,832,261,340,855,331,759,656,096,818,481,418,914,826,268,799. This is a finite verification. The general prime-reset conjecture is open.

Run `python3 -B verify_countdown.py` from this directory. The verifier uses Python's standard library and exact arithmetic. It reconstructs every jump, checks a complete prime factorization of the invariant 9(n+a(n))+8 at each positive jump, and verifies the primality witnesses recursively using Lucas's criterion. The separate Lean files give the countdown and collision arguments. The project reduction divides the remaining conjecture into a terminal and a continuing collision case. [Project submission](https://github.com/lefttosolve2/open-math-agents/pull/162277)

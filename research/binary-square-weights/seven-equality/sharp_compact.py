"""Replay the sharp lower bound using the reduced prefix collision graph."""
from verify_prefix_dag import analyze
from seven_standard import verify

if __name__ == '__main__':
    analyze()
    verify()

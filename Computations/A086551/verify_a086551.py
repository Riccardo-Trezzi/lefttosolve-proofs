"""Exact, dependency-free verification of the A086551 counterexample.

The counterexample is already credited in OEIS to David Wasserman (2005).
Run with --exhaustive to independently sieve all smaller positive candidates.
"""
from array import array
import argparse
import json
from math import isqrt, prod
from pathlib import Path


def factor(n):
    result = {}
    d = 2
    while d * d <= n:
        while n % d == 0:
            result[d] = result.get(d, 0) + 1
            n //= d
        d += 1
    if n > 1:
        result[n] = result.get(n, 0) + 1
    return result


def tau(n):
    return prod(e + 1 for e in factor(n).values())


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--exhaustive', action='store_true')
    args = parser.parse_args()
    n, witness = 17, 983040
    assert factor(n) == {17: 1}
    assert factor(witness) == {2: 16, 3: 1, 5: 1}
    assert factor(witness - 1) == {241: 1, 4079: 1}
    assert tau(witness) == 68
    assert tau(witness - 1) == 4
    assert tau(witness) == n * tau(witness - 1)

    # If 17 | tau(k), some exponent e in the prime factorization of k
    # has 17 | (e+1), hence e>=16. Below witness, the only possible
    # prime for such an exponent is 2, and its exponent must be 16.
    assert 3**16 > witness
    assert 2**33 > witness
    assert witness == 2**16 * 15
    # Therefore every possible k <= witness is 2**16*m, with m odd<=15.
    candidates = []
    for m in range(1, 16, 2):
        k = 2**16 * m
        match = tau(k) == n * tau(k - 1)
        assert match == (k == witness)
        candidates.append({
            'm': m, 'k': k,
            'factorization_k': factor(k),
            'factorization_predecessor': factor(k - 1),
            'tau_k': tau(k), 'tau_predecessor': tau(k - 1),
            'satisfies_ratio_17': match,
        })

    report = {
        'problem': 'https://lefttosolve.com/p/oeis-a086551',
        'original_source': 'https://oeis.org/A086551',
        'original_credit': 'David Wasserman, 2005-03-24',
        'new_discovery': False,
        'index': n,
        'a_n': witness,
        'composite_predecessor': witness - 1,
        'predecessor_prime_factors': [241, 4079],
        'minimality': 'Exhaustive factorization-pattern argument',
        'candidates': candidates,
        'verified': True,
        'exhaustive_sieve': None,
    }
    if args.exhaustive:
        counts = array('I', [0]) * (witness + 1)
        for divisor in range(1, witness + 1):
            for multiple in range(divisor, witness + 1, divisor):
                counts[multiple] += 1
        matches = [k for k in range(2, witness + 1)
                   if counts[k] == n * counts[k - 1]]
        assert matches == [witness]
        report['exhaustive_sieve'] = {
            'lower_bound': 2, 'upper_bound': witness, 'matches': matches,
        }
    out = Path(__file__).with_name('a086551_verification.json')
    out.write_text(json.dumps(report, indent=2) + '\n', encoding='utf-8')
    print(json.dumps(report, indent=2))


if __name__ == '__main__':
    main()

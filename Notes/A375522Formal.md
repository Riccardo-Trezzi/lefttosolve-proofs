A counterexample to the prime greedy sum conjecture

Riccardo Trezzi, with OpenAI Codex

Let pₙ be the nth prime and S₀ = 0, and choose the smallest positive integer aₙ for which Sₙ = Sₙ₋₁ + 1/(pₙaₙ) remains strictly below one, so that aₙ = floor(1/[pₙ(1 − Sₙ₋₁)]) + 1. The conjecture recorded in [OEIS A375522](https://oeis.org/A375522) asserts that the reduced denominator of Sₙ exceeds its numerator by one, apart from the two stated exceptions n = 4 and n = 6. At n = 42 the difference is five, giving an additional exception.

The prime multiplier is essential to the statement being refuted, since the OEIS title writes k where its Maple, Mathematica and Python programs use prime(k), and the displayed fractions and [Sloane's seminar slides](https://neilsloane.com/doc/EMOct2024.pdf) agree with the programs. The formalization follows that prime version, which is also specified by [A375781](https://oeis.org/A375781). The proof uses that prime version throughout.

Put dₙ = 1 − Sₙ. Direct exact arithmetic gives d₇ = 1/892896284280. Whenever dₙ = 1/D, write p for the next prime and u = p − (D mod p), which satisfies 1 ≤ u ≤ p. The greedy choice then gives

\[
d_{n+1}=\frac{u}{D(D+u)}.
\]

If u divides D², this is again a unit fraction with denominator D(D+u)/u. The finite certificate checks that divisibility at every step from 8 through 41, retaining residues of the successive denominators without constructing the enormous integers themselves. Division is justified by an exact congruence, since D ≡ R modulo M and u dividing M imply that D(D+u)/u is congruent to R(R+u)/u modulo M/u whenever these quotients are integral.

At the end of that calculation the denominator D₄₁ satisfies

\[
D_{41}\equiv56\pmod {181},\qquad D_{41}\equiv5\pmod {125}.
\]

The next prime is p₄₂ = 181, hence u = 125, while gcd(125,D₄₁²) = 25, and therefore

\[
d_{42}=\frac{125}{D_{41}(D_{41}+125)}
=\frac{5}{D_{41}(D_{41}+125)/25}
\]

is in lowest terms, with numerator five. Passing from the reduced positive fraction d₄₂ to S₄₂ = 1 − d₄₂ preserves its denominator and makes the difference between denominator and numerator exactly five.

The earlier repository release contains three independent exact computations for this example. This extension supplies a formal proof from the prime greedy recurrence, including the finite prime prefix, the symbolic denominator transitions and the reduced fraction calculation. The finite witness is the index 42, so no assertion about an infinite search is needed.

The source conjecture is attributed to Rémy Sigrist and N. J. A. Sloane in the OEIS entry, whose sequence material is distributed under [CC BY SA 4.0](https://oeis.org/wiki/The_OEIS_End-User_License_Agreement). Searches of the entry, the cited seminar, the Left to Solve catalogue and public GitHub discussions found no earlier external refutation at the time of this verification, and historical priority remains unestablished.

# ROVGRID: Rational Integral Closure and the Unique Pi Cutoff

**Amit Mike Rov — independent researcher**  
13 December 2026 · Initial public research manuscript

## Abstract
A positive integer conservation problem is constructed from three elementary real integrals. At the dimension A=3 selected by the ROVGRID shell-balance theorem, its complete solution set is a one-parameter affine lattice. The associated rational sequence increases strictly toward 22/7, and its tenth term is the unique maximal term strictly below pi. The integral evaluations, exhaustive integer parameterization, uniqueness, monotonicity, cutoff and connection to the selected shell core are machine-checked in Lean. The conservation condition is explicit; the result does not assert a derivation of pi or of physical laws from bare distinction.

## 1. Integral construction
For real A let s=2A. Define B=1+integral from 0 to s of 1 dx, C=1+integral from 0 to s of (x+1/2) dx, and F=integral from 0 to B of C dx minus integral from 0 to s of 1 dx. Evaluation gives B=1+2A, C=1+A(2A+1), F=BC−s. At A=3 these are s=6, B=7, C=22 and F=148. The shell theorem selects A=3 and k=2 in its stated domain (see the unified manuscript). Integer and real definitions agree by integral_bridge.

## 2. Exhaustive integer solutions
Impose CJ−FS=s on positive integers S,J. The equation is equivalent to 11(J−7)=74(S−1). As gcd(11,74)=1, S=11n+1 and J=74n+7 for a unique integer n. Positivity forces n≥0. Conversely these expressions satisfy the equation and positivity for every such n. This proves necessity and sufficiency, not merely a sample of solutions.

## 3. Rational sequence
Put N=FS and D=BJ. The exact ratio Q(n)=N/D is (1628n+148)/(518n+49)=22/7−6/(518n+49). The positive denominator increases strictly, so Q increases strictly and tends to 22/7.

The classical bounds 3.14159 < pi < 3.14160 and rational comparisons imply Q(9)=14800/4711 < pi < Q(10)=16428/5229. Thus Q(n)<pi if and only if n≤9 for nonnegative integer n. The unique maximal term below pi is Q(9), the tenth term. The formal pi_cutoff proof uses Mathlib's rigorous pi bounds. This is an optimum in the declared family, not a globally best rational approximation.

## 4. Lattice and reduced sequences
Before reduction the points (D,N) lie on 22D−7N=42. Consecutive points differ by 74(7,22); at n=9 the displacement is 666 primitive lattice steps. The additional divisibility condition 148|N is essential: the full line has other lattice points, including closer approximations below pi.

Writing Q in lowest terms gives numerator 148(11n+1)/gcd(11n+1,21) and denominator (518n+49)/gcd(11n+1,21). Indeed gcd(148,518n+49)=1 because the latter is odd and 12 mod 37. The identity 11(518n+49)−518(11n+1)=21 and gcd(11,21)=1 establish the formula. These reduced-sequence and lattice observations are elementary accompanying deductions, not additional claims of Lean certification. See the OEIS candidate record; no A-number or novelty determination has been obtained.

## 5. Verification and scope
The exact source revision bdd92dc3b78fd41d623dca1df669c989775c0c52 passed [Lean run 44](https://github.com/RovGrid/Theory-1/actions/runs/49074150869) on 13 December 2026. All 16 RationalIntegralClosure axiom reports list only standard Lean axioms (propext, Classical.choice, Quot.sound as applicable); none list sorryAx or a custom axiom. The earlier shell proof is retained. The conservation condition and integral construction are stated assumptions/definitions, and residual_not_forced explicitly distinguishes the chosen residual condition from alternative residuals. No peer review, physical validation, or priority claim is implied.

[Verified Lean source](https://github.com/RovGrid/Theory-1/blob/bdd92dc3b78fd41d623dca1df669c989775c0c52/ROVGRID_RationalIntegralClosure.lean) · [Unified manuscript](ROVGRID.md) · [Verification record](ROVGRID_VERIFICATION.md)

# ROVGRID — OEIS candidate data (not submitted)

Contributor proposing the rational family: Amit Mike Rov. These are research notes for human review, not an OEIS submission or a claim of priority. Duplicate search remains incomplete; no A-number has been assigned to either candidate.

For n >= 0 define Q(n)=(1628n+148)/(518n+49)=22/7-6/(518n+49). Write Q(n)=N(n)/D(n) in lowest terms.

## Candidate 1: numerators

Offset: 0.

148, 592, 3404, 5032, 2220, 1184, 9916, 3848, 13172, 14800, 5476, 18056, 2812, 7104, 22940, 24568, 8732, 27824, 29452, 1480, 32708, 34336, 11988, 37592, 39220, 13616, 6068, 44104, 15244, 47360, 48988, 16872, 52244, 7696, 18500, 57128, 58756, 20128, 62012, 63640

N(n) = 148(11n+1)/gcd(11n+1,21).

## Candidate 2: denominators

Offset: 0.

49, 189, 1085, 1603, 707, 377, 3157, 1225, 4193, 4711, 1743, 5747, 895, 2261, 7301, 7819, 2779, 8855, 9373, 471, 10409, 10927, 3815, 11963, 12481, 4333, 1931, 14035, 4851, 15071, 15589, 5369, 16625, 2449, 5887, 18179, 18697, 6405, 19733, 20251

D(n) = (518n+49)/gcd(11n+1,21).

## Verification

Since 148=4*37 and 518n+49 is odd and congruent to 12 modulo 37, gcd(148,518n+49)=1. Also 11(518n+49)-518(11n+1)=21 and gcd(11,21)=1. Thus gcd(1628n+148,518n+49)=gcd(11n+1,21). The terms above were independently computed with integer gcd and checked against this formula for n=0 through 39. Q(9)=14800/4711. The rational family tends monotonically to 22/7, not pi.

The separate sequence n^2+n+1 already corresponds to OEIS A002061 with an index shift; do not propose it as new.

[OEIS contribution instructions](https://oeis.org/SubmitN.html) and [AI policy](https://oeis.org/wiki/Use_of_AI_for_OEIS_Submissions): human review, attribution, independent duplicate check and author understanding are required; do not paste AI-generated comments or perform bulk automated submissions.

## Formal companion

[Lean run 44](https://github.com/RovGrid/Theory-1/actions/runs/49074150869) verified the underlying rational family, complete integer solution parameterization and unique cutoff below pi. The reduced-sequence gcd formula above is an accompanying arithmetic proof, not a separate Lean theorem in run 44. No OEIS entry has been submitted.

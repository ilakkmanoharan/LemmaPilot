# Two fastest-runner grids for five relative speeds

Let \(d\ge 3\) be odd and fix a stationary reference runner. Give the five other runners the distinct integer speeds
\[
1,\quad d,\quad d+1,\quad 2d+1,\quad 3d-1.
\]
The target distance is \(1/6\). Write \(F(t)=\min_v\|tv\|\), where \(\|x\|\) is distance to the nearest integer. Two pairs containing the fastest speed give the following exact maxima.

| Pair | Grid denominator | Maximum of \(F\) on the grid |
| --- | --- | --- |
| \(1,3d-1\) | \(3d\) | \((d-1)/(6d)\) |
| \(d+1,3d-1\) | \(4d\) | \(1/4\) for \(d\equiv1\pmod4\), and \((d-1)/(4d)\) for \(d\equiv3\pmod4\) |

## The grid with denominator \(3d\)

Take \(t=a/(3d)\). If \(3\mid a\), the runner of speed \(d\) meets the reference runner. Otherwise the phases at speeds \(1,d+1,2d+1\) are \(t,t+1/3,t+2/3\) in some order modulo one. Their smallest distance to the origin is \(\|3t\|/3=\|a/d\|/3\). As \(d\) is odd, it is at most \((d-1)/(6d)\).

One of the two consecutive integers \((d-1)/2,(d+1)/2\) is coprime to three. Take that numerator. The three equally spaced phases attain the upper bound, speed \(d\) has distance \(1/3\), and speed \(3d-1\) has the same distance as speed \(1\). Thus the grid maximum is exactly \((d-1)/(6d)<1/6\).

## The grid with denominator \(4d\)

Take the member \(a\) of \(\{d-1,d+1\}\) congruent to \(2\) modulo four. At \(t=a/(4d)\), the speed \(d\) has phase \(1/2\), speed \(d+1\) has phase \(1/2+t\), and speed \(2d+1\) has phase \(t\) modulo one. Speed \(3d-1\) is congruent to \(-(d+1)\) modulo \(4d\). Hence
\[
F(t)=\min(t,1/2-t)=\tfrac14-\tfrac1{4d}\ \ge\ \tfrac16.
\]

For the exact maximum, consider any numerator \(a\). When \(4\mid a\), speed \(d\) has zero distance. When \(a\equiv2\pmod4\), speeds \(1,d+1\) have antipodal positions on the circle. When \(a\) is odd, speeds \(1,2d+1\) have antipodal positions. Such a pair always gives minimum distance at most \(1/4\), with equality only at positions \(1/4,3/4\). Thus equality requires \(t=1/4\) or \(3/4\) modulo one. For \(d\equiv1\pmod4\), time \(1/4\) attains equality. For \(d\equiv3\pmod4\), speed \(d+1\) has zero distance at both times. All grid distances are integer multiples of \(1/(4d)\), so the displayed witness is optimal in this last case.

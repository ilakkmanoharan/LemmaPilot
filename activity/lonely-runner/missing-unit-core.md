# A fastest-pair rule when one coprime speed is missing

Take an integer \(N\ge3\), delete one speed \(s\) coprime to \(N\) from \(\{1,\ldots,N-1\}\), and call the remaining set \(S\). Add any real speed \(V>\max S\). For a stationary observer, some pair \((V,b)\) with \(b\in S\) supplies a time \(k/(V+b)\), with nonnegative integer \(k\), at which all speeds have clearance at least \(1/N\). A common positive real scaling of all speeds just rescales the witness time. When \(V\) is irrational every such pair gives strict clearance.

Let \(a\in\{1,\ldots,N-1\}\) satisfy \(as\equiv-1\pmod N\). At \(t_0=a/N\) the fractional parts of the phases \(vt_0\), for \(v\in S\), are exactly \(1/N,2/N,\ldots,(N-2)/N\). A small positive displacement of time gives strict clearance on the whole core. The residue \((N-2)/N\) belongs to the speed \(b_2\equiv2s\pmod N\) in \(S\). On any \((V,b)\) grid the paired phases are negatives of each other modulo one, so it suffices to check the core.

**Integer fastest speed.** If \(b=-V\bmod N\) is in \(S\), then \(V+b\) is a multiple of \(N\), and \(t_0\) belongs to the required grid. Otherwise \(V\equiv0\) or \(-s\pmod N\). Pair with \(b=b_2\), set \(q=V+b\), and round \(qt_0\) upwards to the next integer. The displacement of time is \(e/(Nq)\), where \(e=-aq\bmod N\) equals 2 or 1 respectively. A speed \(v\) whose initial residue is at most \((N-3)/N\) moves forward by strictly less than \(2/N\). The only other speed is \(b\), and it moves forward by at most \(1/N\) because \(2b\le q\). All phases stay in the closed middle interval \([1/N,(N-1)/N]\).

**Rational fastest speed.** Write \(V=P/Q\) in lowest terms and suppose \(Q\ge2\). For any partner \(b\) define \(q=P+Qb\). The times \(k/(V+b)=Qk/q\) modulo one exhaust the denominator-\(q\) grid because \(\gcd(Q,q)=1\). We only need the core to have the required distances modulo one, since the paired speed matches at the actual time \(Qk/q\).

We choose a core partner for which the least nonnegative residue \(e=-a(P+Qb)\bmod N\) satisfies \(e\le Q\).

- If \(\gcd(Q,N)=1\), the partner classes giving \(e=0,1,2\) are distinct. At least one avoids the two omitted classes \(0,s\).
- If \(g=\gcd(Q,N)>1\), set \(e=-aP\bmod g\). The linear congruence modulo \(N\) for this value of \(e\) has \(g\) partner classes, equally spaced by \(N/g\), because \(a\) is a unit. If \(g\ge3\), at least one is in \(S\). For \(g=2\), the two classes differ by \(N/2\). They cannot be \(0,s\) because \(N\) is even, \(N\ge4\), and \(s\) is coprime to \(N\). We obtain \(e<g\le Q\).

Rounding \(qt_0\) upwards gives a denominator-\(q\) grid time displaced by \(e/(Nq)\). Since \(q=Q(V+b)>Q\max S\), each speed advances by less than \(1/N\), counting zero displacement as well. Thus all core phases lie in the required interval. A nonnegative numerator \(k\) on the original pair grid is the solution of \(Qk\equiv\lceil qa/N\rceil\pmod q\).

**Irrational fastest speed.** For every partner \(b\), the multiples of \(1/(V+b)\) are dense modulo one. Some nonnegative multiple belongs to the open interval just above \(t_0\) where all the core distances exceed \(1/N\). The two paired speeds give the same distance there.

As a separate arithmetic check, the witness construction was evaluated for every \(3\le N\le35\), every missing coprime speed, and every reduced \(P/Q>\max S\) with \(P\le120\) and \(1\le Q\le7\). Exact integer residues verified all 82,265 cases. The proof covers all runner counts and real fastest speeds under the stated assumptions. It has no Lean certification here.

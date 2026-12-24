# Computer-assisted lower bound

Use D = 24200 and U = 100000000. Let B consist of all sphenic n below D. If S is the positive integer reciprocal sum, then

    |T| = DS − Σ_{n in B}(D/n − 1) + Σ_{n in T △ B}|1 − D/n|.

Thus start with UD minus the sum of the ceilings of U(D/n − 1) over B and give each change weight w(n) = min(U, floor(U|1 − D/n|)). This rounds down a lower bound on U|T|.

Primes up to 113 are small, including the middle primes 53 through 113. Large primes run from 127 to 4033. All others above this range are outside. Track middle and large primes. At each tracked p the sum over incident selected n of s(p,n) = (n/p)⁻¹ mod p vanishes modulo p. Indeed multiply by the squarefree least common multiple and cancel its prime-to-p part modulo p. Each member of B has at least two small primes and no outside prime, since 2·127·131 and 6·4034 both exceed D.

## Light terms

Terms with at least two small primes and no outside prime are light. Give each tracked vertex a cap, initially at most U/2. For a light change with weight at least the sum of its incident caps, allocate each such cap to its vertex. Otherwise allocate signed integer shares whose sum is checked against the weight. The optimization in allocate only selects shares. Its convergence is irrelevant.

At a vertex, replace a negative share a by a constant a plus a cost −a for leaving that term unchanged. Record the sum of constants as the offset. All remaining costs are nonnegative. For incoming residue t from selected nonlight terms, let L(t) be the minimum remaining light cost satisfying the congruence, truncated at the initial cap. V::solve starts with the negative of the residue of B, adjusts for reversed choices, and applies one zero-or-one update per change, taking the minimum of skipping and using the change. Entries start at the cap except zero, which starts at zero. Thus omitted changes charged a full cap cannot lower the result. The final fee v is at most L(0), and fees can only decrease after the shares are fixed.

## Nonlight terms

Any selected outside term pays all its tracked fees. The program checks w(4034·2p) and w(4034·pq) for one and two tracked factors, using monotonicity above D. There are no other outside cases with tracked factors.

The remaining terms are edges on two or three large primes. For an edge with third factor a middle prime r, reserve max(ceil(v_r/2), v_r − L_r(s(r,n))) for r. This pays its fee together with its light cost if there is one incident edge, and two reserves suffice if there are more. With no edges the light cost suffices. Outside payments already cover any vertex incident to an outside term.

For every edge its residual weight W covers any one of two or any two of three large fees, as checked in sweep. In the bipartite incidence graph, a component containing a paid large vertex can therefore pay all others by expanding through adjacent edges. In a component containing a simple cycle, each cycle edge pays the next cycle vertex and any off-cycle vertices on that edge. Expansion then suffices. Only incidence trees remain, including isolated vertices.

## Tree verification

For each large p and possible parent edge e, use a table G_p(e). For each possible child edge b at p define

    C_p(b) = W(b) + Σ_{q in b except p} (G_q(b) − v_q),

where only large vertices enter the sum. This is nonnegative by the edge checks. Define F_p(t) as the minimum over subsets A of child edges of

    L_p(t + Σ_{b in A} s(p,b)) + Σ_{b in A} C_p(b),

truncated at v_p. Define G_p(e) by the same minimum at t = s(p,e), forbidding e. These values are computed by zero-or-one updates in calc. A child costing at least v_p can be omitted. Since excluding an edge can only increase a minimum, the unrestricted F table suffices for early rejection of costly children. For an exclusion, step recomputes only if the unrestricted minimizing witness uses the forbidden edge. Otherwise that witness still attains the minimum.

The program accepts only when a full simultaneous update leaves both tables unchanged and F_p(0) = v_p everywhere. The initial tables are nonnegative and the update preserves nonnegativity. At such a fixed point, induction from leaves shows that a rooted subtree excluding its parent edge pays all descendant fees plus at least G_p(e) at its root. Each child edge and its subtrees contribute at least C_p(b) after subtracting the descendant fees. The same argument at the component root gives F_p(0). No assumption about convergence or a maximum tree depth is needed.

Adding all fees and offsets to the rounded starting value gives 459804837637. Division by U and integrality yield **|T| ≥ 4599**.

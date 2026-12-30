# Volume-Free Quantum Pair-Marginal Compatibility on Bounded-Degree Graphs

**James Kurz** · Independent Researcher · [james.kurz@gmail.com](mailto:james.kurz@gmail.com) · [ORCID 0009-0005-1784-7675](https://orcid.org/0009-0005-1784-7675)

Suppose you specify the quantum state of every neighboring pair of particles on a large lattice or network, with every pair agreeing on its shared single-particle states and staying within a small multiplicative cap $0 \le \rho_{uv} \le (1 + \varepsilon)\rho_u \otimes \rho_v$ of the uncorrelated product. How small does $\varepsilon$ have to be before a single global quantum state is guaranteed to realize every pair simultaneously? Even on three qubits, dropping the lower bound on single-particle eigenvalues makes compatibility fail at arbitrarily small positive $\varepsilon$; conversely, prior positive stability bounds either grew worse with the total number of particles $|V|$ or degraded as the local Hilbert-space dimension $d$ grew.

This paper gives a sufficient condition that depends only on the local connectivity $\Delta$ and the single-particle eigenvalue floor $\lambda$, not on the system size $|V|$, and without requiring any bound on local dimension $d$ or any lower bound on pair eigenvalues. On any finite or countably infinite graph of maximum degree $\Delta \ge 2$ (including integer lattices $\mathbb{Z}^D$), a global quantum state exists whenever $\varepsilon \le \max\{10^{-32}\lambda/(\Delta\min\{\sqrt{\Delta}, d^{1/3}\}),\, 10^{-17}\lambda/\Delta^2\}$, giving a purely dimension-free guarantee $\varepsilon \le \max\{10^{-32}\lambda\max\{\Delta^{-3/2}, \lambda^{1/3}\Delta^{-1}\},\, 10^{-17}\lambda\Delta^{-2}\}$. For realistic finite dimensions, an elementary Vizing edge-coloring bound $\lambda/((\Delta+1)(d-\lambda))$ is numerically far larger; the main theorem concerns scaling in $|V|$, $\Delta$, and $d$, while the optimal power of $\Delta$ remains open. Both proofs grow out of one non-commutative matching-heap inversion identity, which also delivers a finite-volume quantum local lemma for relative marginals ($\Delta h/\lambda \le 1/8$) and an absolutely convergent cluster expansion of $\log\tau(G)$ ($h \le 10^{-14}\lambda/\Delta^2$). Upper bounds of the same order in $\lambda$, practical small-dimension bounds, the exact three-qubit radius $r_{\mathrm{mix}}(3, 2) = 1/5$, an exact separable-ray transition, and the exact partial-transpose threshold $1/(d-1)$ for every integer $d \ge 2$ complete the picture.

[Read the paper (PDF)](paper/paper.pdf) · [LaTeX source](paper/paper.tex) · [Deterministic verifier](scripts/verify_quantum_marginals.py) · [Lean 4 companion](lean/README.md)

## Main results

Let $\mathcal{G} = (V, E)$ be a simple graph of maximum degree $\Delta$, with faithful trace-one single-site densities $\rho_v \ge \lambda I_v$ ($0 < \lambda \le 1/2$, local dimensions $2 \le d_v \le 1/\lambda$) and locally consistent pair states $0 \le \rho_{uv} \le (1 + \varepsilon)\rho_u \otimes \rho_v$. Write $d = \max_{uv \in E}\min(d_u, d_v) \le 1/\lambda$.

1. **Volume-free and dimension-free compatibility (Theorem 1.1).** On every finite or countably infinite graph of maximum degree $\Delta \ge 2$, a global state realizing every pair marginal $\rho_{uv}$ exists whenever
   $$\varepsilon \;\le\; \max\!\left\{\frac{10^{-32}\lambda}{\Delta \min\{\sqrt{\Delta},\, d^{1/3}\}},\; \frac{10^{-17}\lambda}{\Delta^2}\right\},$$
   hence without reference to local dimension whenever $\varepsilon \le \max\{10^{-32}\lambda\max\{\Delta^{-3/2}, \lambda^{1/3}\Delta^{-1}\},\, 10^{-17}\lambda\Delta^{-2}\}$. No commutation, edge invertibility, or lower bound on edge eigenvalues is assumed. Both proofs organize around the formal non-commutative matching-heap identity $A_{\mathcal{G}}(t)^{-1} = \sum_{w \text{ reduced}} (-t)^{|w|} D_w$ (Theorem 2.3): Section 4 inverts a positive matching sum with one perturbed matching and repairs marginals by convex separation plus random degree splitting at $n = \min(\Delta, \lceil d^{2/3}\rceil)$; Section 5 develops a reduced-heap cluster expansion around the joint-kernel projection $G$ and extends to infinite graphs by weak* compactness on the quasi-local $C^*$-algebra.

2. **Quantum local lemma for relative marginals and cluster expansion (Theorem 1.2).** On any finite graph $\mathcal{G} = (V, E)$ of maximum degree $\Delta \ge 1$ with edge orthogonal projections $P_e$ whose weighted one-site slices satisfy $E_u(P_e), E_v(P_e) \le h I$ and joint-kernel projection $G$ onto $\bigcap_{e \in E}\ker P_e$:
   - **Finite-volume local lemma:** If $\Delta h/\lambda \le 1/8$, then $\tau(G) \ge (1 - 2\Delta h)^{|V|}$ and $\|E_e(G)/\tau(G) - (I - P_e)\| \le 40\Delta h$ for every edge $e \in E$.
   - **Absolute cluster expansion:** If $h \le 10^{-14}\lambda/\Delta^2$, then $\tau(G) \ge 2^{-|V|}$, $\log\tau(G)$ has an absolutely convergent connected cluster expansion in support activities, and $\|E_e(G)/\tau(G) - (I - P_e)\| \le 1.2 \cdot 10^6 \Delta h$. In this range part (a) already gives the stronger bounds $\tau(G) \ge (1 - 2\Delta h)^{|V|}$ and $40\Delta h$; the new content of part (b) is the absolutely convergent expansion of $\log\tau(G)$ under purely local slice bounds (complementing Mann and Waite, `arXiv:2512.10134`), while the same estimate with $K_e \ne 0$ starts the fixed-point proof of Section 5.

3. **Sharp upper bounds, practical small-dimension bounds, and exact transitions (Theorem 1.3).**
   - **Coherent rank-one upper bound and uniform fixed-$d$ order:** On any graph containing a triangle, for equal local dimension $d \ge 2$ and $0 < \lambda \le 1/d$, $r(\mathcal{G}, d, \lambda) \le \lambda/(1 - (d - 1)\lambda)$ when $(2d - 3)\lambda < 1$ and $1/(d - 1)$ otherwise, so $r(\mathcal{G}, d, \lambda) \le 3\lambda$ uniformly in $d$. This establishes the exact fixed-graph order $\Theta_{\mathcal{G}}(\lambda)$ with constants independent of $d$ (while Remark 6.1 explains why a direct flag embedding into $d \ge 3$ is compatible and fails to give this bound). On any graph with $\Delta \ge 2$, $r_{\mathcal{G}}(\lambda) \le 3\lambda$; on $K_N$ ($N \ge 3$), $r_{K_N}(\lambda) \le 1/(N - 1)$, matching the fixed-$\lambda$ worst-case scaling $\Theta_\lambda(1/\Delta)$.
   - **Practical bounds and exact three-qubit radius:** Vizing edge coloring gives $\varepsilon \le \lambda/((\Delta + 1)(d - \lambda))$. On $K_N$ ($N \ge 3$), random partitioning into triples improves the uniform matching bound for every $N \ge 3, d \ge 4$ to $r(K_N, \le d, \lambda) \ge f_N \lambda/(d + 2 - 3\lambda)$, yielding the exact uniform three-qubit radius $r_{\mathrm{mix}}(3, 2) = 1/5$. On a star $S_\Delta$ with fixed center dimension $d_0$, a Haar ensemble gives a global extension whenever $\varepsilon \le \lambda/(d_0 - \lambda)$ independently of $\Delta$, hence $r_{S_\Delta}(\lambda) \ge \lambda^2/(1 - \lambda^2)$ (noting explicitly that leaf-leaf pairs are correlated and cannot be embedded into graphs with edges between leaves).
   - **Exact transitions:** Along the separable uniform two-edge ray ($d \ge 3$), a global extension exists if and only if $b \le 4d(d - 1)a$. For every integer $d \ge 2$, a uniform-single pair obeying $0 \le \rho_{AB} \le (1 + \varepsilon)I/d^2$ is PPT whenever $\varepsilon \le 1/(d - 1)$, and the Werner state $Y / d^2$, with $Y = (1 + \varepsilon)I - \frac{2d\varepsilon}{d+1}P_{\mathrm{sym}}$, proves this threshold exact for every $d \ge 2$.

## Scope

- **Practical versus asymptotic crossover:** Theorem 1.1 establishes volume-free and dimension-free scaling. For any realistic finite local dimension $d$, the elementary Vizing bound $\lambda/((\Delta + 1)(d - \lambda))$ is numerically far stronger: the $10^{-17}\lambda/\Delta^2$ bound beats Vizing only when $d > \lambda + 10^{17}\Delta^2/(\Delta + 1)$, and the $10^{-32}$ bound beats $10^{-17}\lambda/\Delta^2$ only when $\Delta > 10^{30}$ (or $\Delta > 10^{15}d^{1/3}$).
- **Finite volume in Theorem 1.2:** Both the normalized kernel quotient $E_e(G)/\tau(G)$ and the global cluster series for $\log\tau(G)$ are strictly finite-volume statements; on infinitely many disjoint edges with rank-one projections, $\tau(G_m) \to 0$.
- **Open problems:** The joint $(N, \lambda)$ order on $K_N$ remains open between $\lambda\max\{N^{-3/2}, \lambda^{1/3}/N\}$ and $\min\{\lambda, 1/N\}$, as does tightening the prefactors $10^{-17}$ and $10^{-32}$ toward accessible constants.

## Lean 4 Companion

A standalone Lean 4.37.0 companion library in [`lean/`](lean/) proves **33 public theorems** across two `module`-headed libraries (`QuantumWitnessesAndTransition.lean`, 17 theorems; `PPTThresholdAndKernelBounds.lean`, 16 theorems). [`lean/Audit.lean`](lean/Audit.lean) checks the signatures and axioms of all 33 public theorems strictly over `[propext, Classical.choice, Quot.sound]` (zero `sorry`, zero `admit`, zero `native_decide`, zero `unsafe`, zero custom axioms).

No part of Theorem 1.1, Theorem 1.2, or Theorem 2.3 is formalized in Lean. Against this manuscript, `QuantumWitnessesAndTransition.lean` formalizes positivity of the uniform two-edge witness $W$ for all $d \ge 2$, the Gram-vector inequality behind necessity and the marginal equations and positivity behind sufficiency for the separable-ray transition ($d \ge 3$), plus witness and positivity-floor identities for a three-qubit family not otherwise used in this paper; `PPTThresholdAndKernelBounds.lean` formalizes the scalar PPT threshold algebra $1/(d - 1)$, a finite-dimensional spectral-gap inequality for sums of projections, the scalar matching and diagonal-witness thresholds, plus auxiliary deletion-ray, parameter, and spin inequalities from an earlier version of this work. All reductions from density matrices to these inequalities, the complete-positivity and Werner-state PPT arguments, and all proofs of Sections 2-5 remain conventional mathematical proofs in [`paper/paper.pdf`](paper/paper.pdf); see [`lean/FIDELITY_MANIFEST.md`](lean/FIDELITY_MANIFEST.md) for the per-theorem status against this paper.

## Reproducing the checks

Run the zero-dependency Python 3 verifier, YAML metadata checks, social-preview dimension check, and temporary-directory LaTeX build:

```sh
./verify_all.sh
```

Or run the deterministic verifier directly (pure Python 3 standard library, no third-party packages required):

```sh
python3 -B -W error scripts/verify_quantum_marginals.py
```

The verifier checks six exact-rational and combinatorial suites: all eight Section 4 parameter inequalities plus the sharpened degree-splitting conditions across 189 $(d, \lambda, \Delta)$ triples and practical crossover points; exact rational evaluation of the Section 5 restoration polynomial maximum $p_0 = 94.5$, all five derivative rows ($0.3590973\ldots < 0.37$), the starting constant ($1{,}135{,}952.04 < 1.2 \cdot 10^6$), exact reduced-heap counts on $K_4$ at lengths 1 through 5 ($6, 27, 120, 534, 2376$), and exhaustive induced-matching checks on paths and even cycles; the coherent rank-one upper bound across ten sampled dimensions through $d = 10^4$ and direct flag-embedding compatibility for $d = 3, \dots, 20$; the triple bound versus Vizing matching across $N = 3, \dots, 30$ and $d = 4, \dots, 20$, exact rational $LDL^T$ positivity of the $8 \times 8$ Pauli witness proving $r_{\mathrm{mix}}(3, 2) = 1/5$, and Haar star checks; the exact separable-ray transition ($d = 3, \dots, 25$) plus direct rational pivoted $LDL^T$ verification of the $d \times d$ uniform witness blocks $W_c$ ($d = 2, \dots, 12$) and all-$d$ rational Gram matrix; and the exact Werner $P_{\mathrm{sym}}$ PPT threshold for $d = 2, \dots, 16$ (including explicit $d^2 \times d^2$ rational partial-transpose matrices for $d = 2, 3, 4$).

Lean checks are local only (GitHub Actions runs the Python verifier and LaTeX build, not Lean). To run the local Lean 4.37.0 companion checks (requires Lean 4.37.0 / Lake), pass `--with-lean`:

```sh
./verify_all.sh --with-lean
```

## Repository layout

- [`paper/`](paper/): Manuscript ([`paper.tex`](paper/paper.tex) and [`paper.pdf`](paper/paper.pdf)) and CC BY 4.0 license notice ([`paper/LICENSE.md`](paper/LICENSE.md)).
- [`lean/`](lean/): Lean 4.37.0 companion library (`QuantumWitnessesAndTransition.lean`, `PPTThresholdAndKernelBounds.lean`, `Audit.lean`, [`FIDELITY_MANIFEST.md`](lean/FIDELITY_MANIFEST.md), [`formalization.yaml`](lean/formalization.yaml), and [`lean/verify_all.sh`](lean/verify_all.sh)).
- [`scripts/verify_quantum_marginals.py`](scripts/verify_quantum_marginals.py): Zero-dependency deterministic Python 3 verifier covering all six exact-rational and combinatorial suites.
- [`assets/social-preview.png`](assets/social-preview.png): `1280x640` repository preview card.
- [`verify_all.sh`](verify_all.sh): One-command local runner (default mode matches [`.github/workflows/verify.yml`](.github/workflows/verify.yml); Lean checks run locally via `--with-lean`).

## Program Context

This repository is the quantum-marginal counterpart inside **Program III (Statistical Physics, Realizability & Quantum Marginals)** ([`program-physics-quantum`](https://github.com/jameskurz-personal?tab=repositories&q=topic:program-physics-quantum)), standing alongside the classical continuum and abelian-group pair-correlation realizability work in [`pair-correlation-realizability-high-dimension`](https://github.com/jameskurz-personal/pair-correlation-realizability-high-dimension). Where the classical paper constructs stationary point processes and fractional Cayley clique decompositions under small overlaps, this paper addresses the non-commuting quantum pair-marginal problem on bounded-degree graphs via matching-heap inversion and cluster expansions. For the complete overview across all seven research programs, see [`jameskurz-personal`](https://github.com/jameskurz-personal/jameskurz-personal).

## About

**Authorship and AI disclosure.** I set the mathematical goals and directed the research. AI systems contributed substantially to proof exploration, cross-checking of estimates, exposition, deterministic verification scripts, and the Lean 4.37.0 companion library. The proofs of Theorems 1.1, 1.2, and 1.3 rest on conventional mathematical argument in [`paper/paper.pdf`](paper/paper.pdf), supported by the exact-rational checks in [`scripts/verify_quantum_marginals.py`](scripts/verify_quantum_marginals.py) and the 33 kernel-verified theorems in [`lean/`](lean/). I have not verified every line of every written proof in the manuscript independently by hand, and the manuscript has not yet undergone external human mathematical-physics peer review. Corrections and feedback are welcome at [james.kurz@gmail.com](mailto:james.kurz@gmail.com).

**License and citation.** Verification scripts, Lean 4 source files, `verify_all.sh`, and CI configuration are released under the [MIT License](LICENSE). The manuscript (`paper/paper.pdf`, `paper/paper.tex`), figures, and documentation are released under [CC BY 4.0](paper/LICENSE.md). Citation metadata is provided in [CITATION.cff](CITATION.cff).

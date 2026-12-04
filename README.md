# An Elementary Subexponential Quantitative Upper Bound for Erdős Problem #635

This release package contains the manuscript, compiled PDF, and independent verification scripts for a new elementary quantitative upper bound on the open extremal question of **Erdős Problem #635** ([erdosproblems.com/635](https://www.erdosproblems.com/635)).

## Main Result

Let $t \ge 1$ and $N \ge 1$, and let $M_t(N)$ be the maximum size of $A \subseteq \{1, \dots, N\}$ such that $b - a \ge t \implies (b - a) \nmid b$ for all $a, b \in A$.

> **Theorem.** For every integer $t \ge 1$, there exist an explicit threshold $N_0(t)$ and an absolute constant $C > 0$ such that for all $N \ge N_0(t)$,
> $$M_t(N) \;\le\; \left\lceil \frac{N}{2} \right\rceil + C\, N (\log N)^{2e} \exp\!\left(-\frac{1}{\sqrt{3}}\sqrt{\log N}\right) \;=\; \left\lceil \frac{N}{2} \right\rceil + O_t\!\left(N \exp\!\left(-0.57\sqrt{\log N}\right)\right).$$

### Scope
- **What this resolves:** Exponentially improves the January 2026 qualitative/Elliott-type bound $M_t(N) \le N/2 + O_t(N / \sqrt{\log\log N})$, beating every power of $\log N$ via a completely elementary fractional clique-cover proof.
- **What remains open:** Proving the conjectured $\Theta_t(\log N)$ excess (and exact $M_2(N)$ for all $N$). We also report exact HiGHS MILP verification of $M_2(N) = \lceil N/2 \rceil + \lceil \lfloor \log_2 N \rfloor / 2 \rceil$ up to $N = 800$.

## Contents

- `paper.tex` — Self-contained manuscript (builds cleanly to `paper.pdf` with `tectonic paper.tex`).
- `lean635/` (`Erdos635.lean`, `lakefile.toml`) — Pure Lean 4.37.0-rc1 formalization (zero external dependencies, 0 `sorry`, 0 custom axioms — standard `[propext, Classical.choice, Quot.sound]` only) certifying all 9 core combinatorial, LP-duality, and exact-arithmetic theorems (`erdos635_t1`, `clique_Cad_valid`, `card_inter_Cad_le_one`, `fractional_clique_cover_bound`, `boundary_prime_power_unique`, `caseA_boundary_covered`, `caseB_product_bound`, `E1_card_bound`, `count_multiples_le`). The real-analytic Chebyshev/Abel/Rankin bounds are proved in `paper.tex` and independently checked in `indep_verify_635_sharper.py`.
- `verify_635_sharper.py` — Author's standalone verification script checking the fractional clique cover for $N \in \{3000, 10000, 50000, 200000\}$ and $t \in \{2, 3, 5, 7\}$.
- `indep_verify_635_sharper.py` — Independent from-scratch verification script auditing all cliques, Lemma 2 uniqueness, Chebyshev's bound, Lemma 3 & Lemma 5 inequalities, and 0 coverage violations at $N = 162{,}755 = N_0(t)$.
- `certify_635_exact.cpp` — C++ certifier constructing and verifying exact integral $1$-odd-per-clique covers of $V'_2$ of size $\lceil N/2 \rceil$ for all $N \in [2, 10{,}000] \setminus \{20, 50\}$ plus $N \in \{100{,}000, 500{,}000, 1{,}000{,}000\}$ (certifying exact $M_2(N)$ up to $10{,}000$ and $M_2(10^6) = 500{,}010$).
- `CITATION.cff` / `.zenodo.json` — Citation and Zenodo deposit metadata.
- `SUBMISSION_DRAFTS.md` — Draft PR text for `teorth/erdosproblems` and submission text for `erdosproblemaday.com/submit`.

## Reproducing

```bash
# Build paper.pdf
tectonic paper.tex

# Verify Lean 4 formalization (zero sorry, zero custom axioms)
lean lean635/Erdos635.lean

# Run both independent Python verifiers
python3 verify_635_sharper.py
python3 indep_verify_635_sharper.py
```

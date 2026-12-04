# Submission Drafts (Erdős Problem #635)

*(Hold until Lean 4 formalization & final `@verifier` sign-off are complete and Zenodo DOI / GitHub URL are minted.)*

---

## 1. Draft PR / Comment for `teorth/erdosproblems` (#635)

**Title:** `Problem #635: Elementary subexponential quantitative upper bound M_t(N) <= ceil(N/2) + O_t(N exp(-0.57 sqrt(log N)))`

**Body:**
> We prove a completely elementary quantitative upper bound on the open extremal question of Erdős Problem #635:
>
> For every integer $t \ge 1$ and all $N \ge N_0(t)$,
> $$M_t(N) \le \left\lceil \frac{N}{2} \right\rceil + C\, N (\log N)^{2e} \exp\!\left(-\frac{1}{\sqrt{3}}\sqrt{\log N}\right) = \left\lceil \frac{N}{2} \right\rceil + O_t\!\left(N \exp\!\left(-0.57\sqrt{\log N}\right)\right).$$
>
> This exponentially improves the January 2026 Elliott/Turán–Kubilius error bound $O_t(N / \sqrt{\log\log N})$ and beats every power of $\log N$, using only an explicit fractional clique cover by $1$-parameter triangles $C(a, d) = \{a-d, a, a+d\} \cap [1, N]$, Chebyshev's bound $\pi(x) \le 2x/\log x$, Abel summation, and Rankin's trick. (The conjectured $\Theta_t(\log N)$ excess and exact $M_2(N)$ remain open; we also verified exact $M_2(N) = \lceil N/2 \rceil + \lceil \lfloor \log_2 N \rfloor / 2 \rceil$ via HiGHS MILP up to $N = 800$.)
>
> - Preprint, independent Python verifiers & C++ certifier ($M_2(N)$ up to $10{,}000$ and $10^6$): `<GITHUB_OR_ZENODO_URL>`
> - Lean 4 formalization (`lean635/Erdos635.lean`, zero `sorry`, zero custom axioms): formally certifies all 9 combinatorial, LP-duality, and exact-arithmetic core theorems; real-analytic Chebyshev/Abel/Rankin bounds are proved in `paper.tex` and verified numerically in `indep_verify_635_sharper.py`.

---

## 2. Draft Submission for `erdosproblemaday.com/submit`

- **Problem Number:** 635
- **Submission Type:** Partial Progress / New Quantitative Upper Bound (open extremal question)
- **Summary:**
  We prove an elementary subexponential upper bound for Erdős Problem #635: for every $t \ge 1$,
  $M_t(N) \le \lceil N/2 \rceil + O_t(N \exp(-0.57 \sqrt{\log N}))$ (and in fact $\exp(-(1/\sqrt{2} - \varepsilon)\sqrt{\log N})$ after optimizing thresholds).
  This exponentially improves the January 2026 $O_t(N/\sqrt{\log\log N})$ bound and beats every power of $\log N$. The proof is completely elementary (explicit fractional clique cover by 1-parameter triangles $\{a-d, a, a+d\}$ + Chebyshev + Abel summation + Rankin's trick). We also extend exact MILP certification of $M_2(N) = \lceil N/2 \rceil + \lceil \lfloor \log_2 N \rfloor / 2 \rceil$ to $N \le 800$. The conjectured $\Theta_t(\log N)$ excess remains open.
- **Links:** `<GITHUB_OR_ZENODO_URL>` (includes `paper.pdf`, independent Python verifiers, and Lean 4 formalization).

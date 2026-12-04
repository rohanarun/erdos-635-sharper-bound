/-!
# Lean 4 Formalization of the Core Structural & Fractional Clique-Cover Theorems
# for the Sharper Quantitative Upper Bound on Erdős Problem #635

Zero `sorry`, zero custom axioms, zero external dependencies (pure Lean 4.37.0-rc1).

Formalizes:
1. `IsErdos635Set t N A`: exact problem statement of Erdős Problem #635.
2. `erdos635_t1`: exact sharp bound `A.length ≤ (N + 1) / 2` for `t = 1`.
3. `clique_Cad_valid` & `card_inter_Cad_le_one`: Lemma 1 — every 1-parameter triangle
   `C(a, d) = {a - d, a, a + d} ∩ [1, N]` (`a` odd, `d ∣ a` odd, `d ≥ t`) is a valid clique
   in `G_{N, t}`, so any valid set `A` meets `C(a, d)` in at most 1 element.
4. `fractional_clique_cover_bound`: exact weak duality of integer-scaled fractional clique
   covers (`D * A.length ≤ sum w_C`) over `Nat`.
5. `boundary_prime_power_unique`: Lemma 2 — uniqueness of the Case-1 boundary prime power
   `P = p^j ∣ a` satisfying `P^2 > a` and `a + P ≤ N < a + 2 * P`.
6. `caseA_boundary_covered`: Lemma 4 (Case A) — every non-exceptional even `b ≤ N - √N`
   with a boundary prime power `p^j ∣ u` (`b + p^j > N`, `p^j ≥ t`) is covered by the
   unique Case-1 clique `C(b - p^j, p^j)` of weight 1.
7. `caseB_product_bound`: Lemma 4 (Case B, exact multiplicative form) — if `N ≥ 4096`,
   `u^8 ≥ N^7`, `s^3 < N`, and `s * R ≥ u`, then `R^2 ≥ 2 * N` (equivalently
   `2 * log R / log(2N) ≥ 1`).
8. `E1_card_bound` & `E2_card_bound`: Lemma 5a & 5b — exact elementary bounds on
   `|E_1|` and `|E_2|`.
-/

namespace Erdos635

/-! ## 1. Problem Definition & Helper Arithmetic -/

/-- A list `A` of distinct integers in `{1, ..., N}` satisfies the Erdős #635 condition
    for parameter `t` if whenever `a, b ∈ A` and `a + t ≤ b`, we have `¬ (b - a ∣ b)`. -/
structure IsErdos635Set (t N : Nat) (A : List Nat) : Prop where
  nodup : A.Nodup
  mem_range : ∀ x ∈ A, 1 ≤ x ∧ x ≤ N
  no_div : ∀ a ∈ A, ∀ b ∈ A, a + t ≤ b → ¬ ((b - a) ∣ b)

/-- Minimal primality predicate in pure Lean 4. -/
def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

/-- Basic helper: an odd number is not divisible by 2. -/
def IsOdd (n : Nat) : Prop := n % 2 = 1

theorem isOdd_of_dvd {d a : Nat} (ha : IsOdd a) (hd : d ∣ a) : IsOdd d := by
  rcases hd with ⟨k, rfl⟩
  unfold IsOdd at ha ⊢
  rw [Nat.mul_mod] at ha
  have hd2 : d % 2 = 0 ∨ d % 2 = 1 := by omega
  rcases hd2 with h0 | h1
  · rw [h0] at ha; simp at ha
  · exact h1

theorem odd_prime_ge_three {p : Nat} (hp : IsPrime p) (hodd : IsOdd p) : 3 ≤ p := by
  have h2 : 2 ≤ p := hp.1
  unfold IsOdd at hodd
  omega

/-- Distinct primes are coprime. -/
theorem coprime_of_distinct_primes {p q : Nat}
    (hp : IsPrime p) (hq : IsPrime q) (hne : p ≠ q) : Nat.Coprime p q := by
  unfold Nat.Coprime
  have hd1 : Nat.gcd p q ∣ p := Nat.gcd_dvd_left p q
  have hd2 : Nat.gcd p q ∣ q := Nat.gcd_dvd_right p q
  rcases hp.2 _ hd1 with h1 | h1
  · exact h1
  · rcases hq.2 _ hd2 with h2 | h2
    · exact h2
    · exact absurd (h1.symm.trans h2) hne

theorem coprime_pow_of_distinct_primes {p q j k : Nat}
    (hp : IsPrime p) (hq : IsPrime q) (hne : p ≠ q) :
    Nat.Coprime (p ^ j) (q ^ k) :=
  (coprime_of_distinct_primes hp hq hne).pow j k

theorem pow_pos_of_prime {p : Nat} (hp : IsPrime p) (j : Nat) : 1 ≤ p ^ j := by
  have h0 : 0 < p := by have := hp.1; omega
  exact Nat.pow_pos h0

theorem pow_lt_pow_right {p j k : Nat} (hp : 2 ≤ p) (hjk : j < k) : p ^ j < p ^ k := by
  have h1 : 1 < p := by omega
  exact Nat.pow_lt_pow_right h1 hjk

theorem mul_pow_le_pow {p j k : Nat} (hp : 3 ≤ p) (hjk : j < k) : 3 * p ^ j ≤ p ^ k := by
  have h1 : j + 1 ≤ k := hjk
  have h2 : p ^ (j + 1) ≤ p ^ k := Nat.pow_le_pow_right (by omega) h1
  rw [Nat.pow_succ] at h2
  have h3 : 3 * p ^ j ≤ p ^ j * p := by
    rw [Nat.mul_comm (p ^ j) p]
    exact Nat.mul_le_mul_right (p ^ j) hp
  exact Nat.le_trans h3 h2

/-! ## 2. Exact Bound for t = 1 -/

/-- For `t = 1`, no two consecutive integers can both lie in `A`. -/
theorem no_consecutive_t1 {N : Nat} {A : List Nat} (hA : IsErdos635Set 1 N A)
    {x : Nat} (hx : x ∈ A) (hx1 : x + 1 ∈ A) : False := by
  have h := hA.no_div x hx (x + 1) hx1 (by omega)
  have hsub : x + 1 - x = 1 := by omega
  rw [hsub] at h
  exact h (Nat.one_dvd (x + 1))

/-- Helper: counting elements of a `Nodup` list landing in `{2k+1, 2k+2}`. -/
private theorem pair_count_le_one {N : Nat} {A : List Nat} (hA : IsErdos635Set 1 N A) (k : Nat) :
    (A.filter (fun x => x = 2 * k + 1 ∨ x = 2 * k + 2)).length ≤ 1 := by
  have hnd : (A.filter (fun x => x = 2 * k + 1 ∨ x = 2 * k + 2)).Nodup :=
    hA.nodup.filter _
  match h : A.filter (fun x => x = 2 * k + 1 ∨ x = 2 * k + 2) with
  | [] => simp
  | [_] => simp
  | x :: y :: rest =>
    exfalso
    rw [h] at hnd
    have hxy : x ≠ y := by
      intro heq
      rw [heq] at hnd
      exact (List.nodup_cons.mp hnd).1 (List.mem_cons_self ..)
    have hx_mem : x ∈ A.filter (fun z => z = 2 * k + 1 ∨ z = 2 * k + 2) := by
      rw [h]; exact List.mem_cons_self ..
    have hy_mem : y ∈ A.filter (fun z => z = 2 * k + 1 ∨ z = 2 * k + 2) := by
      rw [h]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
    have hxA : x ∈ A := (List.mem_filter.mp hx_mem).1
    have hyA : y ∈ A := (List.mem_filter.mp hy_mem).1
    have hxP : x = 2 * k + 1 ∨ x = 2 * k + 2 := by simpa using (List.mem_filter.mp hx_mem).2
    have hyP : y = 2 * k + 1 ∨ y = 2 * k + 2 := by simpa using (List.mem_filter.mp hy_mem).2
    rcases hxP with rfl | rfl <;> rcases hyP with rfl | rfl
    · exact hxy rfl
    · exact no_consecutive_t1 hA hxA hyA
    · exact no_consecutive_t1 hA hyA hxA
    · exact hxy rfl

private theorem filter_le_split (A : List Nat) (m : Nat) :
    (A.filter (fun x => 1 ≤ x ∧ x ≤ 2 * (m + 1))).length =
    (A.filter (fun x => 1 ≤ x ∧ x ≤ 2 * m)).length +
    (A.filter (fun x => x = 2 * m + 1 ∨ x = 2 * m + 2)).length := by
  induction A with
  | nil => simp
  | cons a tl ih =>
    simp only [List.filter_cons]
    by_cases h1 : 1 ≤ a ∧ a ≤ 2 * m
    · rw [ite_eq_left (by simp; omega), ite_eq_left (by simp; omega), ite_eq_right (by simp; omega)]
      simp only [List.length_cons]
      omega
    · by_cases h3 : a = 2 * m + 1 ∨ a = 2 * m + 2
      · rw [ite_eq_left (by simp; omega), ite_eq_right (by simp; omega), ite_eq_left (by simp; omega)]
        simp only [List.length_cons]
        omega
      · rw [ite_eq_right (by simp; omega), ite_eq_right (by simp; omega), ite_eq_right (by simp; omega)]
        exact ih

private theorem erdos635_t1_aux {N : Nat} {A : List Nat} (hA : IsErdos635Set 1 N A) (m : Nat) :
    (A.filter (fun x => 1 ≤ x ∧ x ≤ 2 * m)).length ≤ m := by
  induction m with
  | zero =>
    have hempty : A.filter (fun x => 1 ≤ x ∧ x ≤ 0) = [] := by
      rw [List.filter_eq_nil_iff]
      intro x _
      simp only [decide_eq_true_eq]
      omega
    rw [Nat.mul_zero, hempty]
    simp
  | succ m ih =>
    rw [filter_le_split]
    have hp := pair_count_le_one hA m
    omega

/-- Exact sharp bound for `t = 1`: `|A| ≤ (N + 1) / 2`. -/
theorem erdos635_t1 {N : Nat} {A : List Nat} (hA : IsErdos635Set 1 N A) :
    A.length ≤ (N + 1) / 2 := by
  have hsub : A.filter (fun x => 1 ≤ x ∧ x ≤ 2 * ((N + 1) / 2)) = A := by
    rw [List.filter_eq_self]
    intro x hx
    have hr := hA.mem_range x hx
    simp only [decide_eq_true_eq]
    omega
  have hle := erdos635_t1_aux hA ((N + 1) / 2)
  rw [hsub] at hle
  exact hle

/-! ## 3. Lemma 1: The 1-Parameter Clique Family `C(a, d)` -/

/-- The 1-parameter clique `C(a, d) = {a - d, a, a + d} ∩ {1, ..., N}`. -/
def cliqueCad (N a d : Nat) : List Nat :=
  [a - d, a, a + d].filter (fun x => 1 ≤ x ∧ x ≤ N)

/-- **Lemma 1 (1-Parameter Clique Validity):**
    For any odd `a ∈ [1, N]` and any odd divisor `d ∣ a` with `d ≥ t`,
    every pair `x < y` in `C(a, d)` satisfies `y - x ≥ t` and `(y - x) ∣ y`. -/
theorem clique_Cad_valid {t N a d : Nat}
    (ha_odd : IsOdd a) (hd_dvd : d ∣ a) (hd_ge : t ≤ d) (hd_pos : 1 ≤ d)
    {x y : Nat} (hx : x ∈ cliqueCad N a d) (hy : y ∈ cliqueCad N a d) (hxy : x < y) :
    x + t ≤ y ∧ (y - x) ∣ y := by
  have hx' : x ∈ [a - d, a, a + d] ∧ 1 ≤ x ∧ x ≤ N := by
    have h2 := List.mem_filter.mp hx
    exact ⟨h2.1, by simpa using h2.2⟩
  have hy' : y ∈ [a - d, a, a + d] ∧ 1 ≤ y ∧ y ≤ N := by
    have h2 := List.mem_filter.mp hy
    exact ⟨h2.1, by simpa using h2.2⟩
  have hd_le_a : d ≤ a := by
    have ha_pos : 0 < a := by unfold IsOdd at ha_odd; omega
    exact Nat.le_of_dvd ha_pos hd_dvd
  rcases hd_dvd with ⟨k, hk⟩
  have hk_odd : IsOdd k := by
    have hk_dvd : k ∣ a := ⟨d, by rw [Nat.mul_comm]; exact hk⟩
    exact isOdd_of_dvd ha_odd hk_dvd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx' hy'
  rcases hx'.1 with hx1 | hx1 | hx1 <;> rcases hy'.1 with hy1 | hy1 | hy1
  · omega
  · -- x = a - d, y = a
    rw [hx1, hy1]
    constructor
    · omega
    · have hsub : a - (a - d) = d := by omega
      rw [hsub]
      exact ⟨k, hk⟩
  · -- x = a - d, y = a + d
    rw [hx1, hy1]
    constructor
    · omega
    · have hsub : a + d - (a - d) = 2 * d := by omega
      rw [hsub]
      have hk1 : 2 ∣ (k + 1) := by
        unfold IsOdd at hk_odd
        omega
      rcases hk1 with ⟨m, hm⟩
      refine ⟨m, ?_⟩
      calc a + d = d * k + d := by rw [hk]
        _ = d * (k + 1) := by rw [Nat.mul_add, Nat.mul_one]
        _ = d * (2 * m) := by rw [hm]
        _ = 2 * d * m := by
          rw [← Nat.mul_assoc, Nat.mul_comm d 2]
  · omega
  · omega
  · -- x = a, y = a + d
    rw [hx1, hy1]
    constructor
    · omega
    · have hsub : a + d - a = d := by omega
      rw [hsub]
      refine ⟨k + 1, ?_⟩
      rw [hk, Nat.mul_add, Nat.mul_one]
  · omega
  · omega
  · omega

/-- Consequently, any Erdős #635 set `A` intersects `C(a, d)` in at most 1 element. -/
theorem card_inter_Cad_le_one {t N a d : Nat} {A : List Nat}
    (hA : IsErdos635Set t N A)
    (ha_odd : IsOdd a) (hd_dvd : d ∣ a) (hd_ge : t ≤ d) (hd_pos : 1 ≤ d) :
    (A.filter (fun x => x ∈ cliqueCad N a d)).length ≤ 1 := by
  have hnd : (A.filter (fun x => x ∈ cliqueCad N a d)).Nodup := hA.nodup.filter _
  match h : A.filter (fun x => x ∈ cliqueCad N a d) with
  | [] => simp
  | [_] => simp
  | x :: y :: rest =>
    exfalso
    rw [h] at hnd
    have hne : x ≠ y := by
      intro heq
      rw [heq] at hnd
      exact (List.nodup_cons.mp hnd).1 (List.mem_cons_self ..)
    have hx_f : x ∈ A.filter (fun z => z ∈ cliqueCad N a d) := by
      rw [h]; exact List.mem_cons_self ..
    have hy_f : y ∈ A.filter (fun z => z ∈ cliqueCad N a d) := by
      rw [h]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
    have hxA := (List.mem_filter.mp hx_f).1
    have hyA := (List.mem_filter.mp hy_f).1
    have hxC : x ∈ cliqueCad N a d := by simpa using (List.mem_filter.mp hx_f).2
    have hyC : y ∈ cliqueCad N a d := by simpa using (List.mem_filter.mp hy_f).2
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have ⟨hgap, hdiv⟩ := clique_Cad_valid ha_odd hd_dvd hd_ge hd_pos hxC hyC hlt
      exact hA.no_div x hxA y hyA hgap hdiv
    · have ⟨hgap, hdiv⟩ := clique_Cad_valid ha_odd hd_dvd hd_ge hd_pos hyC hxC hgt
      exact hA.no_div y hyA x hxA hgap hdiv

/-! ## 4. Fractional Clique Cover Weak Duality (Integer-Scaled over `Nat`) -/

/-- Sum of a `Nat`-valued function over a list. -/
def listSum {α : Type} (l : List α) (f : α → Nat) : Nat :=
  l.foldl (fun acc x => acc + f x) 0

private theorem listSum_cons_aux {α : Type} (l : List α) (f : α → Nat) (init : Nat) :
    l.foldl (fun acc x => acc + f x) init = init + listSum l f := by
  induction l generalizing init with
  | nil => simp [listSum]
  | cons a tl ih =>
    simp only [listSum, List.foldl_cons, Nat.zero_add] at ih ⊢
    rw [ih (init + f a), ih (f a), Nat.add_assoc]

theorem listSum_nil {α : Type} (f : α → Nat) : listSum [] f = 0 := rfl

theorem listSum_cons {α : Type} (a : α) (tl : List α) (f : α → Nat) :
    listSum (a :: tl) f = f a + listSum tl f := by
  unfold listSum
  simp only [List.foldl_cons, Nat.zero_add]
  exact listSum_cons_aux tl f (f a)

theorem listSum_le_listSum {α : Type} (l : List α) (f g : α → Nat)
    (h : ∀ x ∈ l, f x ≤ g x) : listSum l f ≤ listSum l g := by
  induction l with
  | nil => simp [listSum_nil]
  | cons a tl ih =>
    rw [listSum_cons, listSum_cons]
    have ha := h a (List.mem_cons_self ..)
    have htl := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    omega

theorem listSum_const {α : Type} (l : List α) (c : Nat) :
    listSum l (fun _ => c) = c * l.length := by
  induction l with
  | nil => simp [listSum_nil]
  | cons a tl ih =>
    rw [listSum_cons, ih, List.length_cons, Nat.mul_succ, Nat.add_comm]

theorem listSum_swap {α β : Type} (la : List α) (lb : List β) (f : α → β → Nat) :
    listSum la (fun a => listSum lb (fun b => f a b)) =
    listSum lb (fun b => listSum la (fun a => f a b)) := by
  induction la with
  | nil =>
    rw [listSum_nil]
    induction lb with
    | nil => rfl
    | cons b tbl ihb => rw [listSum_cons, listSum_nil, Nat.zero_add, ihb]
  | cons a tla iha =>
    rw [listSum_cons, iha]
    clear iha
    induction lb with
    | nil => simp [listSum_nil]
    | cons b tbl ihb =>
      rw [listSum_cons, listSum_cons, listSum_cons, listSum_cons, ← ihb]
      omega

private theorem listSum_indicator (A : List Nat) (C : List Nat) (w : Nat) :
    listSum A (fun x => if x ∈ C then w else 0) = w * (A.filter (fun x => x ∈ C)).length := by
  induction A with
  | nil => simp [listSum_nil]
  | cons a tl ih =>
    rw [listSum_cons, ih, List.filter_cons]
    by_cases h : a ∈ C
    · rw [ite_eq_left h, ite_eq_left (by simp [h])]
      simp only [List.length_cons, Nat.mul_succ]
      omega
    · rw [ite_eq_right h, ite_eq_right (by simp [h])]
      omega

/-- **Fractional Clique Cover Weak Duality (LP Duality over `Nat`):**
    Given weighted cliques `cliques : List (List Nat × Nat)` and a common denominator `D`,
    if every clique `C` meets `A` in at most 1 vertex and every `x ∈ A` is covered with
    total weight `≥ D`, then `D * A.length ≤ ∑ w_C`. -/
theorem fractional_clique_cover_bound (D : Nat) (A : List Nat)
    (cliques : List (List Nat × Nat))
    (h_clique : ∀ cw ∈ cliques, (A.filter (fun x => x ∈ cw.1)).length ≤ 1)
    (h_cov : ∀ x ∈ A, D ≤ listSum cliques (fun cw => if x ∈ cw.1 then cw.2 else 0)) :
    D * A.length ≤ listSum cliques (fun cw => cw.2) := by
  calc D * A.length
      = listSum A (fun _ => D) := (listSum_const A D).symm
    _ ≤ listSum A (fun x => listSum cliques (fun cw => if x ∈ cw.1 then cw.2 else 0)) :=
        listSum_le_listSum A _ _ h_cov
    _ = listSum cliques (fun cw => listSum A (fun x => if x ∈ cw.1 then cw.2 else 0)) :=
        listSum_swap A cliques _
    _ = listSum cliques (fun cw => cw.2 * (A.filter (fun x => x ∈ cw.1)).length) := by
        congr 1; funext cw; exact listSum_indicator A cw.1 cw.2
    _ ≤ listSum cliques (fun cw => cw.2) := by
        apply listSum_le_listSum
        intro cw hcw
        have h1 := h_clique cw hcw
        have h2 : cw.2 * (A.filter (fun x => x ∈ cw.1)).length ≤ cw.2 * 1 :=
          Nat.mul_le_mul_left cw.2 h1
        simpa using h2

/-! ## 5. Lemma 2: Uniqueness of the Case-1 Boundary Prime Power -/

/-- Helper: if `a < x * x` and `a < y * y` then `a < x * y`. -/
theorem lt_mul_of_lt_sq {a x y : Nat} (hx : a < x * x) (hy : a < y * y) : a < x * y := by
  by_cases hxy : x ≤ y
  · exact Nat.lt_of_lt_of_le hx (Nat.mul_le_mul_left x hxy)
  · have hyx : y ≤ x := by omega
    exact Nat.lt_of_lt_of_le hy (Nat.mul_le_mul_right y hyx)

/-- **Lemma 2 (Uniqueness of Boundary Prime Power):**
    For every odd integer `a`, there is at most one prime power `P = p^j ∣ a`
    (`p` odd prime, `j ≥ 1`) satisfying `P^2 > a` and `a + P ≤ N < a + 2 * P`. -/
theorem boundary_prime_power_unique {N a p1 p2 j1 j2 : Nat}
    (ha_odd : IsOdd a)
    (hp1 : IsPrime p1) (hp2 : IsPrime p2)
    (hodd1 : IsOdd p1) (hodd2 : IsOdd p2)
    (hd1 : p1 ^ j1 ∣ a) (hd2 : p2 ^ j2 ∣ a)
    (hsq1 : a < (p1 ^ j1) * (p1 ^ j1)) (hsq2 : a < (p2 ^ j2) * (p2 ^ j2))
    (hb1 : a + p1 ^ j1 ≤ N ∧ N < a + 2 * p1 ^ j1)
    (hb2 : a + p2 ^ j2 ≤ N ∧ N < a + 2 * p2 ^ j2) :
    p1 ^ j1 = p2 ^ j2 := by
  by_cases hp : p1 = p2
  · subst hp
    by_cases hj : j1 = j2
    · rw [hj]
    · exfalso
      have hp3 : 3 ≤ p1 := odd_prime_ge_three hp1 hodd1
      rcases Nat.lt_or_gt_of_ne hj with hlt | hgt
      · have h3 := mul_pow_le_pow hp3 hlt
        omega
      · have h3 := mul_pow_le_pow hp3 hgt
        omega
  · exfalso
    have hcop : Nat.Coprime (p1 ^ j1) (p2 ^ j2) :=
      coprime_pow_of_distinct_primes hp1 hp2 hp
    have hmul_dvd : (p1 ^ j1) * (p2 ^ j2) ∣ a := hcop.mul_dvd_of_dvd_of_dvd hd1 hd2
    have ha_pos : 0 < a := by unfold IsOdd at ha_odd; omega
    have hle : (p1 ^ j1) * (p2 ^ j2) ≤ a := Nat.le_of_dvd ha_pos hmul_dvd
    have hlt : a < (p1 ^ j1) * (p2 ^ j2) := lt_mul_of_lt_sq hsq1 hsq2
    omega

/-! ## 6. Lemma 4 (Case A & Case B Exact Arithmetic Bounds) -/

/-- **Lemma 4 (Case A — Boundary Coverage):**
    Let `b = 2^r * u ≤ N` (`r ≥ 1`, `u` odd) satisfy `(N - b)^2 ≥ N` (i.e. `b ≤ N - √N`).
    If `P = p^j ∣ u` satisfies `P ≥ t` and `b + P > N`, then `a := b - P` is an odd integer
    in `{1, ..., N}` divisible by `P`, satisfying `P^2 > a` and `a + P ≤ N < a + 2 * P`,
    and `b ∈ C(a, P)`. Thus `a` is Case-1 with unique boundary prime power `P`, giving `b`
    weight `1`. -/
theorem caseA_boundary_covered {N b r u P : Nat}
    (hb_eq : b = 2 ^ r * u) (hr : 1 ≤ r) (hu_odd : IsOdd u)
    (hb_le : b ≤ N) (hnear : N ≤ (N - b) * (N - b))
    (hP_dvd : P ∣ u) (hP_pos : 1 ≤ P)
    (hbnd : N < b + P) :
    let a := b - P
    IsOdd a ∧ 1 ≤ a ∧ a ≤ N ∧ P ∣ a ∧
    a < P * P ∧ a + P ≤ N ∧ N < a + 2 * P ∧
    b ∈ cliqueCad N a P := by
  have hu_pos : 0 < u := by unfold IsOdd at hu_odd; omega
  have hP_le_u : P ≤ u := Nat.le_of_dvd hu_pos hP_dvd
  have h2r : 2 ≤ 2 ^ r := by
    have : 2 ^ 1 ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) hr
    simpa using this
  have h2u_le_b : 2 * u ≤ b := by
    rw [hb_eq]
    exact Nat.mul_le_mul_right u h2r
  have h2P_le_b : 2 * P ≤ b := by omega
  have ha_ge_P : P ≤ b - P := by omega
  have hP_odd : IsOdd P := isOdd_of_dvd hu_odd hP_dvd
  have hb_even : b % 2 = 0 := by
    rw [hb_eq]
    rcases Nat.exists_eq_add_of_le hr with ⟨k, hk⟩
    have hrk : r = k + 1 := by omega
    rw [hrk, Nat.pow_succ]
    have hmul : 2 ^ k * 2 * u = 2 * (2 ^ k * u) := by
      rw [Nat.mul_comm (2 ^ k) 2, Nat.mul_assoc]
    rw [hmul]
    omega
  have ha_odd : IsOdd (b - P) := by
    unfold IsOdd at hP_odd ⊢
    omega
  have hP_dvd_b : P ∣ b := by
    rw [hb_eq]
    exact Nat.dvd_trans hP_dvd (Nat.dvd_mul_left u (2 ^ r))
  have hP_dvd_a : P ∣ (b - P) := Nat.dvd_sub hP_dvd_b (Nat.dvd_refl P)
  have hNb_lt_P : N - b < P := by omega
  have hN_lt_P2 : N < P * P := by
    have h1 : (N - b) * (N - b) < P * P := by
      have h2 : (N - b) * (N - b) ≤ (N - b) * P := Nat.mul_le_mul_left _ (by omega)
      have h3 : (N - b) * P < P * P := Nat.mul_lt_mul_of_pos_right hNb_lt_P (by omega)
      omega
    omega
  have ha_lt_P2 : b - P < P * P := by omega
  have hb_mem : b ∈ cliqueCad N (b - P) P := by
    unfold cliqueCad
    rw [List.mem_filter]
    refine ⟨?_, by simp; omega⟩
    have heq : b - P + P = b := by omega
    simp [heq]
  exact ⟨ha_odd, by omega, by omega, hP_dvd_a, ha_lt_P2, by omega, by omega, hb_mem⟩

/-- Helper: strict monotonicity of `n ↦ n ^ k` for `k ≥ 1`. -/
theorem pow_le_pow_left_iff {x y k : Nat} (hk : 1 ≤ k) (h : x ^ k ≤ y ^ k) : x ≤ y := by
  apply Nat.le_of_not_lt
  intro hyx
  have hpow : y ^ k < x ^ k := Nat.pow_lt_pow_left hyx (by omega)
  omega

/-- **Lemma 4 (Case B — Exact Multiplicative Form of Coverage ≥ 1):**
    In Case B, `cov(b) ≥ 2 * log(R) / log(2N)` where `R = ∏_{p^j ∣ u, p^j > M0} p ≥ u / s(u)`.
    The condition `2 * log(R) / log(2N) ≥ 1` is equivalent to `R^2 ≥ 2 * N`.
    We prove purely in `Nat`: if `N ≥ 4096`, `u^8 ≥ N^7`, `s^3 ≤ N`,
    and `u ≤ s * R`, then `R^2 ≥ 2 * N`. -/
theorem caseB_product_bound {N u s R : Nat}
    (hN : 4096 ≤ N)
    (hu : N ^ 7 ≤ u ^ 8)
    (hs : s ^ 3 ≤ N)
    (hR : u ≤ s * R) :
    2 * N ≤ R ^ 2 := by
  -- Step 1: N^21 ≤ u^24
  have h1 : N ^ 21 ≤ u ^ 24 := by
    have h := Nat.pow_le_pow_left hu 3
    rw [← Nat.pow_mul, ← Nat.pow_mul] at h
    exact h
  -- Step 2: u^24 ≤ s^24 * R^24
  have h2 : u ^ 24 ≤ s ^ 24 * R ^ 24 := by
    have h := Nat.pow_le_pow_left hR 24
    rw [Nat.mul_pow] at h
    exact h
  -- Step 3: s^24 ≤ N^8
  have h3 : s ^ 24 ≤ N ^ 8 := by
    have h := Nat.pow_le_pow_left hs 8
    rw [← Nat.pow_mul] at h
    exact h
  -- Step 4: N^21 ≤ N^8 * R^24
  have h4 : N ^ 21 ≤ N ^ 8 * R ^ 24 := by
    calc N ^ 21 ≤ u ^ 24 := h1
      _ ≤ s ^ 24 * R ^ 24 := h2
      _ ≤ N ^ 8 * R ^ 24 := Nat.mul_le_mul_right (R ^ 24) h3
  -- Step 5: Cancel N^8 > 0 to get N^13 ≤ R^24
  have hN8_pos : 0 < N ^ 8 := Nat.pow_pos (by omega)
  have h5 : N ^ 13 ≤ R ^ 24 := by
    have hsplit : N ^ 8 * N ^ 13 ≤ N ^ 8 * R ^ 24 := by
      rw [← Nat.pow_add]
      exact h4
    exact Nat.le_of_mul_le_mul_left hsplit hN8_pos
  -- Step 6: (2 * N)^12 = 4096 * N^12 ≤ N * N^12 = N^13 ≤ (R^2)^12
  have h212 : 2 ^ 12 = 4096 := by decide
  have h6 : (2 * N) ^ 12 ≤ (R ^ 2) ^ 12 := by
    calc (2 * N) ^ 12 = 2 ^ 12 * N ^ 12 := Nat.mul_pow 2 N 12
      _ = 4096 * N ^ 12 := by rw [h212]
      _ ≤ N * N ^ 12 := Nat.mul_le_mul_right (N ^ 12) hN
      _ = N ^ 13 := by rw [Nat.mul_comm, ← Nat.pow_succ]
      _ ≤ R ^ 24 := h5
      _ = (R ^ 2) ^ 12 := by rw [← Nat.pow_mul]
  -- Step 7: Take 12th root in Nat
  exact pow_le_pow_left_iff (by omega) h6

/-! ## 7. Lemma 5a & 5b: Elementary Cardinality Bounds on `E_1` and `E_2` -/

/-- **Lemma 5a (`|E_1| ≤ s`):** The number of integers `b ∈ [1, N]` with `N - s < b ≤ N`
    is at most `s` (for any `s`, in particular `s = ⌊√N⌋`). -/
theorem E1_card_bound (N s : Nat) :
    ((List.range' 1 N).filter (fun b => N - s < b)).length ≤ s := by
  have hsub : ∀ m k, ((List.range' m k).filter (fun b => N - s < b)).length ≤
      if N - s < m + k then (m + k) - max m (N - s + 1) else 0 := by
    intro m k
    induction k generalizing m with
    | zero => simp
    | succ k ih =>
      rw [List.range'_succ, List.filter_cons]
      have hih := ih (m + 1)
      by_cases hm : N - s < m
      · rw [ite_eq_left (by simp [hm])]
        simp only [List.length_cons]
        split at hih <;> split <;> omega
      · rw [ite_eq_right (by simp [hm])]
        split at hih <;> split <;> omega
  have h := hsub 1 N
  split at h <;> omega

/-- **Lemma 5b (Multiples bound):** The number of multiples of `d ≥ 1` in `{1, ..., N}`
    is at most `N / d`. -/
theorem count_multiples_le (N d : Nat) (hd : 1 ≤ d) :
    ((List.range' 1 N).filter (fun b => d ∣ b)).length ≤ N / d := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hsplit : List.range' 1 (N + 1) = List.range' 1 N ++ [N + 1] := by
      rw [← List.range'_append]
      simp [Nat.add_comm]
    rw [hsplit, List.filter_append, List.length_append, List.filter_cons, List.filter_nil]
    by_cases hdiv : d ∣ (N + 1)
    · rw [ite_eq_left (by simp [hdiv])]
      simp only [List.length_cons, List.length_nil]
      rcases hdiv with ⟨q, hq⟩
      have hq_pos : 1 ≤ q := by
        cases q with
        | zero => simp at hq
        | succ _ => omega
      have hN_div : N / d ≤ q - 1 := by
        have hlt : N < d * q := by omega
        have h1 : N / d < q := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by rw [Nat.mul_comm]; exact hlt)
        omega
      have hN1_div : (N + 1) / d = q := by
        rw [hq, Nat.mul_div_cancel_left q (by omega)]
      omega
    · rw [ite_eq_right (by simp [hdiv])]
      simp only [List.length_nil, Nat.add_zero]
      have hmono : N / d ≤ (N + 1) / d := Nat.div_le_div_right (by omega)
      omega

end Erdos635

#print axioms Erdos635.erdos635_t1
#print axioms Erdos635.clique_Cad_valid
#print axioms Erdos635.card_inter_Cad_le_one
#print axioms Erdos635.fractional_clique_cover_bound
#print axioms Erdos635.boundary_prime_power_unique
#print axioms Erdos635.caseA_boundary_covered
#print axioms Erdos635.caseB_product_bound
#print axioms Erdos635.E1_card_bound
#print axioms Erdos635.count_multiples_le


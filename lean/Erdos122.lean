import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.Squarefree
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Tactic

/-!
# Erdős Problem #122: Complete Elementary Resolution for `φ`, `σ`, and Bounded-Convolution Functions

Proves unconditionally in unmodified stock Lean `4.33.1` (zero `sorry`, zero custom axioms,
zero `native_decide`, zero PNT/Chebyshev):

1. Explicit monotone diverging pure-`Nat` witness `FUp x := (Finset.Iic x).sup F0` with
   `F0 x := x / M x` and `M x := max 2 (Nat.sqrt (Nat.sqrt (Nat.log 2 x / 2)))`.
   Satisfies `Monotone FUp`, `Tendsto FUp atTop atTop` (no `1/x` loophole),
   `F0 x ≤ FUp x ≤ 2 * x / M x`, `FUp n / φ(n) → 0` on natural density 1, and
   `FUp n / σ(n) → 0` pointwise for all `n ≥ 1`.
2. Master theorem `master_window_bound`: for any `f : ℕ → ℝ` with `0 ≤ f n` for `n ≥ 1` and
   `f n / n = ∑ d ∈ n.divisors, c d / d` (`|c d| ≤ K`, `0 ≤ K`), for ALL `x : ℕ` with
   `48 ≤ x` and ALL real `h ≥ F0 x`:
     `#{n ∈ [1, ⌊x+h⌋] : x ≤ n + f n ≤ x + h} ≤ (25 + 3 * K) * h`.
3. Explicit corollaries refuting clustering (`∀ h ≥ FUp(x)`, both `ℕ`- and `ℝ`-intervals):
   - `erdos_122_totient` (`Nat.totient`)
   - `erdos_122_sigma` (`ArithmeticFunction.sigma 1`)
   - `erdos_122_dedekindPsi` (Dedekind `ψ`)
   - `erdos_122_sigma_k` (`σ_k(n) / n^(k-1)`, `k ≥ 1`)
4. Inverted-ratio closure (`Theorem 4`): for any monotone positive `F : ℕ → ℝ` with
   `φ(n)/F(n) → 0` or `σ(n)/F(n) → 0` on density 1, `F x / x → ∞` and clustering fails
   with asymptotic ratio `≤ 1` (`erdos_122_inverted_totient`, `erdos_122_inverted_sigma`).
-/

namespace Erdos122

open Filter BigOperators
open scoped ArithmeticFunction.sigma ArithmeticFunction.Moebius

/-! ## Section 1: Explicit witness functions `M`, `F0`, `FUp` -/

/-- Slowly growing pure-`Nat` divisor `M x = max 2 ⌊(⌊log₂ x⌋ / 2)^(1/4)⌋`. -/
def M (x : ℕ) : ℕ := max 2 (Nat.sqrt (Nat.sqrt (Nat.log 2 x / 2)))

/-- Base pure-`Nat` interval width `F0 x = ⌊x / M x⌋`. -/
def F0 (x : ℕ) : ℕ := x / M x

/-- Monotone non-decreasing pure-`Nat` interval width `FUp x = max_{t ≤ x} F0 t`. -/
def FUp (x : ℕ) : ℕ := (Finset.Iic x).sup F0

lemma two_le_M (x : ℕ) : 2 ≤ M x := le_max_left _ _

lemma M_pos (x : ℕ) : 0 < M x := lt_of_lt_of_le (by norm_num) (two_le_M x)

lemma M_mono : Monotone M := by
  intro a b hab
  exact max_le_max_left 2 (Nat.sqrt_le_sqrt (Nat.sqrt_le_sqrt
    (Nat.div_le_div_right (Nat.log_mono_right hab))))

lemma tendsto_M_atTop : Tendsto M atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  refine ⟨2 ^ (2 * b ^ 4), fun x hx => ?_⟩
  have hlog : 2 * b ^ 4 ≤ Nat.log 2 x :=
    Nat.le_log_of_pow_le (by norm_num) hx
  have hdiv : b ^ 4 ≤ Nat.log 2 x / 2 := by omega
  have hs1 : b ^ 2 ≤ Nat.sqrt (Nat.log 2 x / 2) := by
    rw [Nat.le_sqrt]; nlinarith
  have hs2 : b ≤ Nat.sqrt (Nat.sqrt (Nat.log 2 x / 2)) := by
    rw [Nat.le_sqrt]; nlinarith
  exact le_trans hs2 (le_max_right _ _)

lemma F0_le_FUp (x : ℕ) : F0 x ≤ FUp x :=
  Finset.le_sup (f := F0) (Finset.mem_Iic.mpr le_rfl)

lemma FUp_mono : Monotone FUp := by
  intro a b hab
  exact Finset.sup_mono (Finset.Iic_subset_Iic.mpr hab)

lemma F0_pow_bound {x : ℕ} (hM : 3 ≤ M x) : 2 * (M x) ^ 4 ≤ Nat.log 2 x := by
  have heq : M x = Nat.sqrt (Nat.sqrt (Nat.log 2 x / 2)) := by
    unfold M at hM ⊢; omega
  have h1 : (M x) ^ 2 ≤ Nat.sqrt (Nat.log 2 x / 2) := by
    rw [heq]; simpa [pow_two] using Nat.sqrt_le (Nat.sqrt (Nat.log 2 x / 2))
  have h2 : ((M x) ^ 2) ^ 2 ≤ Nat.log 2 x / 2 :=
    le_trans (Nat.pow_le_pow_left h1 2) (by simpa [pow_two] using Nat.sqrt_le (Nat.log 2 x / 2))
  have h3 : (M x) ^ 4 ≤ Nat.log 2 x / 2 := by
    calc (M x) ^ 4 = ((M x) ^ 2) ^ 2 := by ring
      _ ≤ Nat.log 2 x / 2 := h2
  omega

lemma F0_upper_bound {x k : ℕ} (h : M x < k) (_ : 3 ≤ k) :
    x < 2 ^ (2 * k ^ 4) := by
  by_contra hx
  push Not at hx
  have hlog : 2 * k ^ 4 ≤ Nat.log 2 x := Nat.le_log_of_pow_le (by norm_num) hx
  have hdiv : k ^ 4 ≤ Nat.log 2 x / 2 := by omega
  have hs1 : k ^ 2 ≤ Nat.sqrt (Nat.log 2 x / 2) := by
    rw [Nat.le_sqrt]; nlinarith
  have hs2 : k ≤ Nat.sqrt (Nat.sqrt (Nat.log 2 x / 2)) := by
    rw [Nat.le_sqrt]; nlinarith
  have : k ≤ M x := le_trans hs2 (le_max_right _ _)
  omega

lemma nat_le_two_pow (n : ℕ) : n ≤ 2 ^ n :=
  Nat.le_of_lt (Nat.lt_two_pow_self)

lemma FUp_le_two_x_div_M (x : ℕ) : (FUp x : ℝ) ≤ 2 * (x : ℝ) / (M x : ℝ) := by
  suffices h : ∀ t ≤ x, (F0 t : ℝ) ≤ 2 * (x : ℝ) / (M x : ℝ) by
    unfold FUp
    have hmax : ∀ s : Finset ℕ, (∀ t ∈ s, (F0 t : ℝ) ≤ 2 * (x : ℝ) / (M x : ℝ)) →
        ((s.sup F0 : ℕ) : ℝ) ≤ 2 * (x : ℝ) / (M x : ℝ) := by
      intro s
      induction s using Finset.cons_induction with
      | empty =>
        intro _
        simp only [Finset.sup_empty, bot_eq_zero, Nat.cast_zero]
        positivity
      | cons a s ha ih =>
        intro hall
        rw [Finset.sup_cons]
        change (((max (F0 a) (s.sup F0) : ℕ)) : ℝ) ≤ 2 * (x : ℝ) / (M x : ℝ)
        rw [Nat.cast_max]
        exact max_le (hall a (Finset.mem_cons_self a s))
          (ih (fun t ht => hall t (Finset.mem_cons_of_mem ht)))
    exact hmax (Finset.Iic x) (fun t ht => h t (Finset.mem_Iic.mp ht))
  intro t ht
  have hMt_pos : (0 : ℝ) < (M t : ℝ) := by exact_mod_cast M_pos t
  have hMx_pos : (0 : ℝ) < (M x : ℝ) := by exact_mod_cast M_pos x
  have hF0t : (F0 t : ℝ) ≤ (t : ℝ) / (M t : ℝ) := by
    rw [le_div_iff₀ hMt_pos]
    exact_mod_cast Nat.div_mul_le_self t (M t)
  have hMt_le : M t ≤ M x := M_mono ht
  by_cases hcase0 : M t = M x
  · calc (F0 t : ℝ) ≤ (t : ℝ) / (M x : ℝ) := by rwa [hcase0] at hF0t
      _ ≤ (x : ℝ) / (M x : ℝ) := by gcongr
      _ ≤ 2 * (x : ℝ) / (M x : ℝ) := by
        rw [mul_div_assoc]
        have : (0 : ℝ) ≤ (x : ℝ) / (M x : ℝ) := by positivity
        linarith
  · by_cases hcase1 : M t + 1 = M x
    · have hMt2 : 2 ≤ M t := two_le_M t
      have hratio : (M x : ℝ) ≤ 2 * (M t : ℝ) := by
        exact_mod_cast (show M x ≤ 2 * M t by omega)
      calc (F0 t : ℝ) ≤ (t : ℝ) / (M t : ℝ) := hF0t
        _ ≤ (x : ℝ) / (M t : ℝ) := by gcongr
        _ ≤ 2 * (x : ℝ) / (M x : ℝ) := by
          rw [div_le_div_iff₀ hMt_pos hMx_pos]
          nlinarith
    · have hgap : M t + 2 ≤ M x := by omega
      have hMx4 : 4 ≤ M x := by have := two_le_M t; omega
      have hlt : t < 2 ^ (2 * (M x - 1) ^ 4) :=
        F0_upper_bound (by omega) (by omega)
      have hx_ge : 2 ^ (2 * (M x) ^ 4) ≤ x := by
        have hlog := F0_pow_bound (x := x) (by omega)
        have hxpos : x ≠ 0 := by
          intro hx0; subst hx0; simp [M] at hMx4
        exact le_trans (Nat.pow_le_pow_right (by norm_num) hlog) (Nat.pow_log_le_self 2 hxpos)
      have hdiff : M x ≤ 2 * (M x) ^ 4 - 2 * (M x - 1) ^ 4 := by
        set r := M x - 1
        have heq : M x = r + 1 := by omega
        rw [heq]
        have hpoly : 2 * (r + 1) ^ 4 - 2 * r ^ 4 = 8 * r ^ 3 + 12 * r ^ 2 + 8 * r + 2 := by
          have : 2 * (r + 1) ^ 4 = 2 * r ^ 4 + (8 * r ^ 3 + 12 * r ^ 2 + 8 * r + 2) := by ring
          omega
        rw [hpoly]
        have hr3 : 3 ≤ r := by omega
        nlinarith
      have hpow_mul : M x * 2 ^ (2 * (M x - 1) ^ 4) ≤ 2 ^ (2 * (M x) ^ 4) := by
        calc M x * 2 ^ (2 * (M x - 1) ^ 4)
            ≤ 2 ^ (M x) * 2 ^ (2 * (M x - 1) ^ 4) := Nat.mul_le_mul_right _ (nat_le_two_pow _)
          _ = 2 ^ (M x + 2 * (M x - 1) ^ 4) := by rw [← pow_add]
          _ ≤ 2 ^ (2 * (M x) ^ 4) := by
            apply Nat.pow_le_pow_right (by norm_num)
            have hle : 2 * (M x - 1) ^ 4 ≤ 2 * (M x) ^ 4 := by
              have : M x - 1 ≤ M x := Nat.sub_le _ _
              gcongr
            omega
      have htx : M x * t ≤ x :=
        le_trans (Nat.mul_le_mul_left _ (le_of_lt hlt)) (le_trans hpow_mul hx_ge)
      have hF0_le_t : F0 t ≤ t := Nat.div_le_self t (M t)
      calc (F0 t : ℝ) ≤ (t : ℝ) := by exact_mod_cast hF0_le_t
        _ ≤ (x : ℝ) / (M x : ℝ) := by
          rw [le_div_iff₀ hMx_pos]
          have : (t : ℝ) * (M x : ℝ) = (M x : ℝ) * (t : ℝ) := mul_comm _ _
          rw [this]
          exact_mod_cast htx
        _ ≤ 2 * (x : ℝ) / (M x : ℝ) := by
          rw [mul_div_assoc]
          have : (0 : ℝ) ≤ (x : ℝ) / (M x : ℝ) := by positivity
          linarith

lemma factorial_le_two_pow_sq (y : ℕ) : y.factorial ≤ 2 ^ (y ^ 2) := by
  induction y with
  | zero => simp
  | succ y ih =>
    rw [Nat.factorial_succ]
    calc (y + 1) * y.factorial
        ≤ 2 ^ (y + 1) * 2 ^ (y ^ 2) := Nat.mul_le_mul (nat_le_two_pow _) ih
      _ = 2 ^ (y + 1 + y ^ 2) := by rw [← pow_add]
      _ ≤ 2 ^ ((y + 1) ^ 2) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)

lemma lcm_Icc_le_factorial (y : ℕ) : (Finset.Icc 1 y).lcm id ≤ y.factorial := by
  refine Nat.le_of_dvd (Nat.factorial_pos y) ?_
  apply Finset.lcm_dvd
  intro d hd
  rw [Finset.mem_Icc] at hd
  exact Nat.dvd_factorial hd.1 hd.2

lemma lcm_Icc_pos (y : ℕ) : 0 < (Finset.Icc 1 y).lcm id := by
  apply Nat.pos_of_ne_zero
  intro h
  have := Finset.lcm_eq_zero_iff.mp h
  obtain ⟨d, hd, hd0⟩ := this
  rw [Finset.mem_Icc] at hd
  exact (by omega : d ≠ 0) hd0

/-- Lemma 3: exact pure-`Nat` threshold estimates for all `x ≥ 48`. -/
lemma lemma3_bounds {x : ℕ} (hx : 48 ≤ x) :
    24 ≤ F0 x ∧
    M x ≤ F0 x ∧
    (Finset.Icc 1 ((M x) ^ 2)).lcm id ≤ F0 x ∧
    (x : ℝ) / (M x : ℝ) ≤ (25 / 24 : ℝ) * (F0 x : ℝ) := by
  set m := M x
  set y := m ^ 2
  set H := F0 x
  have hm2 : 2 ≤ m := two_le_M x
  have hm_pos : 0 < m := M_pos x
  have hfact_le_H : y.factorial ≤ H := by
    by_cases h2 : m = 2
    · have hy : y = 4 := by simp [y, h2]
      rw [hy]
      change 24 ≤ x / M x
      have : M x = 2 := h2
      rw [this]
      omega
    · have hm3 : 3 ≤ m := by omega
      have hlog : 2 * m ^ 4 ≤ Nat.log 2 x := F0_pow_bound hm3
      have hx_ge : 2 ^ (2 * y ^ 2) ≤ x := by
        have hy2 : 2 * y ^ 2 = 2 * m ^ 4 := by simp [y]; ring
        rw [hy2]
        exact le_trans (Nat.pow_le_pow_right (by norm_num) hlog) (Nat.pow_log_le_self 2 (by omega))
      have hy9 : 9 ≤ y := by simp [y]; nlinarith
      have h2m_lt_y2 : 2 * m ≤ y ^ 2 := by
        have : y ^ 2 = m ^ 4 := by simp [y]; ring
        rw [this]
        have h1 : m * 2 ≤ m * m ^ 3 := Nat.mul_le_mul_left m (by
          have h2 : 9 ≤ m * m := Nat.mul_le_mul hm3 hm3
          have h3 : 27 ≤ m * (m * m) := Nat.mul_le_mul hm3 h2
          calc 2 ≤ 27 := by norm_num
            _ ≤ m * (m * m) := h3
            _ = m ^ 3 := by ring)
        calc 2 * m = m * 2 := by ring
          _ ≤ m * m ^ 3 := h1
          _ = m ^ 4 := by ring
      have h2m_le_pow : 2 * m ≤ 2 ^ (y ^ 2) :=
        le_trans h2m_lt_y2 (nat_le_two_pow _)
      have hm_fact : m * y.factorial ≤ x := by
        calc m * y.factorial
            ≤ (2 * m) * 2 ^ (y ^ 2) := by
              have := factorial_le_two_pow_sq y
              nlinarith
          _ ≤ 2 ^ (y ^ 2) * 2 ^ (y ^ 2) := Nat.mul_le_mul_right _ h2m_le_pow
          _ = 2 ^ (2 * y ^ 2) := by rw [← pow_add, two_mul]
          _ ≤ x := hx_ge
      rw [show H = x / m from rfl, Nat.le_div_iff_mul_le hm_pos]
      simpa [mul_comm] using hm_fact
  have h24_le_fact : 24 ≤ y.factorial := by
    have hy4 : 4 ≤ y := by simp [y]; nlinarith
    calc 24 = (4 : ℕ).factorial := by decide
      _ ≤ y.factorial := Nat.factorial_le hy4
  have h24_le_H : 24 ≤ H := le_trans h24_le_fact hfact_le_H
  have hm_le_fact : m ≤ y.factorial := by
    have hy4 : m ≤ y := by simp [y]; nlinarith
    exact le_trans hy4 (Nat.self_le_factorial y)
  have hm_le_H : m ≤ H := le_trans hm_le_fact hfact_le_H
  have hL_le_H : (Finset.Icc 1 y).lcm id ≤ H :=
    le_trans (lcm_Icc_le_factorial y) hfact_le_H
  have hx_div : (x : ℝ) / (m : ℝ) ≤ (25 / 24 : ℝ) * (H : ℝ) := by
    have hm_r : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
    have hlt : x < m * (H + 1) := by
      have hdiv := Nat.div_add_mod x m
      have hmod := Nat.mod_lt x hm_pos
      have : H = x / m := rfl
      nlinarith
    have hx_le : (x : ℝ) ≤ (m : ℝ) * ((H : ℝ) + 1) := by exact_mod_cast (le_of_lt hlt)
    have hH24 : (24 : ℝ) ≤ (H : ℝ) := by exact_mod_cast h24_le_H
    rw [div_le_iff₀ hm_r]
    nlinarith
  exact ⟨h24_le_H, hm_le_H, hL_le_H, hx_div⟩

/-- `FUp` tends to infinity. -/
lemma tendsto_FUp_atTop : Tendsto FUp atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp tendsto_M_atTop b
  refine ⟨max 48 N, fun x hx => ?_⟩
  have hx48 : 48 ≤ x := le_trans (le_max_left _ _) hx
  have hxN : N ≤ x := le_trans (le_max_right _ _) hx
  exact le_trans (hN x hxN) (le_trans (lemma3_bounds hx48).2.1 (F0_le_FUp x))

/-! ## Section 2: Lemma 1 (Elementary inverse-totient first moment `≤ 3X`) -/

lemma sum_sqfree_inv_totient_eq (n : ℕ) (hn : 0 < n) :
    (n : ℝ) / (n.totient : ℝ) =
      ∑ d ∈ n.divisors.filter Squarefree, (1 : ℝ) / (d.totient : ℝ) := by
  let f1 : ArithmeticFunction ℝ :=
    ⟨fun k => if k = 0 then (0 : ℝ) else
      ∑ d ∈ k.divisors.filter Squarefree, (1 : ℝ) / (d.totient : ℝ), by simp⟩
  let f2 : ArithmeticFunction ℝ :=
    ⟨fun k => if k = 0 then (0 : ℝ) else (k : ℝ) / (k.totient : ℝ), by simp⟩
  have hmul : f1.IsMultiplicative := by
    refine ⟨?_, ?_⟩
    · show f1 1 = 1
      change (if (1 : ℕ) = 0 then (0 : ℝ) else ∑ d ∈ (1 : ℕ).divisors.filter Squarefree, (1 : ℝ) / (d.totient : ℝ)) = 1
      simp only [one_ne_zero, ↓reduceIte, Nat.divisors_one]
      rw [Finset.filter_true_of_mem (fun x hx => by rw [Finset.mem_singleton.mp hx]; exact squarefree_one)]
      simp
    · intro a b hab
      show f1 (a * b) = f1 a * f1 b
      by_cases ha : a = 0
      · subst ha; simp [f1]
      by_cases hb : b = 0
      · subst hb; simp [f1]
      have hab0 : a * b ≠ 0 := mul_ne_zero ha hb
      simp only [f1, ArithmeticFunction.coe_mk, ha, hb, hab0, ↓reduceIte]
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rw [← Finset.sum_product']
      symm
      refine Finset.sum_bij (fun p _ => p.1 * p.2) ?_ ?_ ?_ ?_
      · intro ⟨d1, d2⟩ hp
        simp only [Finset.mem_product, Finset.mem_filter, Nat.mem_divisors] at hp ⊢
        refine ⟨⟨mul_dvd_mul hp.1.1.1 hp.2.1.1, hab0⟩, ?_⟩
        rw [Nat.squarefree_mul (hab.coprime_dvd_left hp.1.1.1 |>.coprime_dvd_right hp.2.1.1)]
        exact ⟨hp.1.2, hp.2.2⟩
      · intro ⟨d1, d2⟩ hp ⟨e1, e2⟩ hq heq
        simp only [Finset.mem_product, Finset.mem_filter, Nat.mem_divisors] at hp hq
        have h1 : d1 = e1 := by
          have hd1e1 : d1 ∣ e1 := by
            have : d1 ∣ e1 * e2 := by rw [← heq]; exact dvd_mul_right d1 d2
            exact (hab.coprime_dvd_left hp.1.1.1 |>.coprime_dvd_right hq.2.1.1).dvd_of_dvd_mul_right this
          have he1d1 : e1 ∣ d1 := by
            have : e1 ∣ d1 * d2 := by rw [heq]; exact dvd_mul_right e1 e2
            exact (hab.coprime_dvd_left hq.1.1.1 |>.coprime_dvd_right hp.2.1.1).dvd_of_dvd_mul_right this
          exact Nat.dvd_antisymm hd1e1 he1d1
        have h2 : d2 = e2 := by
          subst h1
          have hd1pos : 0 < d1 := Nat.pos_of_dvd_of_pos hp.1.1.1 (Nat.pos_of_ne_zero ha)
          exact Nat.eq_of_mul_eq_mul_left hd1pos heq
        exact Prod.ext h1 h2
      · intro d hd
        simp only [Finset.mem_filter, Nat.mem_divisors] at hd
        set d1 := Nat.gcd d a
        set d2 := Nat.gcd d b
        have hmul_eq : d1 * d2 = d := by
          have hcop : Nat.Coprime d1 d2 :=
            hab.coprime_dvd_left (Nat.gcd_dvd_right d a) |>.coprime_dvd_right (Nat.gcd_dvd_right d b)
          have h12 : d1 * d2 ∣ d := hcop.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left d a) (Nat.gcd_dvd_left d b)
          have hd_dvd : d ∣ d1 * d2 := by
            have hd_ab : Nat.gcd d (a * b) = d := Nat.gcd_eq_left hd.1.1
            rw [← hd_ab, hab.gcd_mul]
          exact Nat.dvd_antisymm h12 hd_dvd
        refine ⟨(d1, d2), ?_, hmul_eq⟩
        simp only [Finset.mem_product, Finset.mem_filter, Nat.mem_divisors]
        have hsq1 : Squarefree d1 := hd.2.squarefree_of_dvd (Nat.gcd_dvd_left d a)
        have hsq2 : Squarefree d2 := hd.2.squarefree_of_dvd (Nat.gcd_dvd_left d b)
        exact ⟨⟨⟨Nat.gcd_dvd_right d a, ha⟩, hsq1⟩, ⟨⟨Nat.gcd_dvd_right d b, hb⟩, hsq2⟩⟩
      · intro ⟨d1, d2⟩ hp
        simp only [Finset.mem_product, Finset.mem_filter, Nat.mem_divisors] at hp
        have hcop : Nat.Coprime d1 d2 :=
          hab.coprime_dvd_left hp.1.1.1 |>.coprime_dvd_right hp.2.1.1
        rw [Nat.totient_mul hcop, Nat.cast_mul]
        ring
  have hphi_mul : f2.IsMultiplicative := by
    refine ⟨by simp [f2], ?_⟩
    intro a b hab
    show f2 (a * b) = f2 a * f2 b
    by_cases ha : a = 0; · subst ha; simp [f2]
    by_cases hb : b = 0; · subst hb; simp [f2]
    simp only [f2, ArithmeticFunction.coe_mk, ha, hb, mul_ne_zero ha hb, ↓reduceIte,
      Nat.totient_mul hab, Nat.cast_mul]
    ring
  have hpp : ∀ p k : ℕ, p.Prime → f2 (p ^ k) = f1 (p ^ k) := by
    intro p k hp
    have hpk0 : p ^ k ≠ 0 := pow_ne_zero k hp.ne_zero
    simp only [f1, f2, ArithmeticFunction.coe_mk, hpk0, ↓reduceIte]
    cases k with
    | zero =>
      simp only [pow_zero, Nat.totient_one, Nat.cast_one, div_one, Nat.divisors_one]
      rw [Finset.filter_true_of_mem (fun x hx => by rw [Finset.mem_singleton.mp hx]; exact squarefree_one)]
      simp
    | succ k =>
      have hfilt : (p ^ (k + 1)).divisors.filter Squarefree = {1, p} := by
        ext d
        simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨hd, _⟩, hsq⟩
          obtain ⟨j, _, rfl⟩ := (Nat.dvd_prime_pow hp).mp hd
          match j with
          | 0 => left; rfl
          | 1 => right; simp
          | j + 2 =>
            exfalso
            have hp2 : p * p ∣ p ^ (j + 2) := by
              rw [pow_succ, pow_succ]; exact ⟨p ^ j, by ring⟩
            exact hp.not_isUnit (hsq p hp2)
        · rintro (rfl | rfl)
          · exact ⟨⟨one_dvd _, hpk0⟩, squarefree_one⟩
          · exact ⟨⟨dvd_pow_self _ (Nat.succ_ne_zero k), hpk0⟩, hp.squarefree⟩
      rw [hfilt, Finset.sum_pair hp.ne_one.symm]
      have htot : (p ^ (k + 1)).totient = p ^ k * (p - 1) := by
        rw [Nat.totient_prime_pow hp (Nat.succ_pos k), Nat.succ_sub_one]
      rw [htot, Nat.totient_one, Nat.totient_prime hp]
      simp only [Nat.cast_one, div_one, Nat.cast_pow, Nat.cast_mul,
        Nat.cast_sub (le_of_lt hp.one_lt)]
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
      have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
        linarith
      have hpk_pos : (0 : ℝ) < (p : ℝ) ^ k := by positivity
      field_simp
      ring
  have hfn : f2 = f1 :=
    (ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers f2 hphi_mul f1 hmul).mpr hpp
  have := congrArg (fun g : ArithmeticFunction ℝ => g n) hfn
  simpa [f1, f2, Nat.ne_of_gt hn] using this

lemma prod_one_add_inv_pred_le (m : ℕ) (hm : 2 ≤ m) :
    ∏ k ∈ Finset.Icc 2 m, (1 + (1 : ℝ) / ((k : ℝ) * ((k : ℝ) - 1))) ≤ 3 - 3 / (m : ℝ) := by
  induction m, hm using Nat.le_induction with
  | base =>
    simp only [Finset.Icc_self, Finset.prod_singleton]
    norm_num
  | succ m hm ih =>
    have hmem : m + 1 ∉ Finset.Icc 2 m := by simp
    have hIcc : Finset.Icc 2 (m + 1) = insert (m + 1) (Finset.Icc 2 m) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; constructor <;> intro hk <;> omega
    rw [hIcc, Finset.prod_insert hmem]
    have hm_r : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hpos : (0 : ℝ) ≤ 1 + (1 : ℝ) / (((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) - 1)) := by
      have : (0 : ℝ) ≤ (m : ℝ) := by positivity
      push_cast
      have : (0 : ℝ) ≤ ((m : ℝ) + 1) * ((m : ℝ) + 1 - 1) := by nlinarith
      positivity
    calc (1 + (1 : ℝ) / (((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) - 1))) *
            ∏ k ∈ Finset.Icc 2 m, (1 + (1 : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)))
        ≤ (1 + (1 : ℝ) / (((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) - 1))) * (3 - 3 / (m : ℝ)) :=
          mul_le_mul_of_nonneg_left ih hpos
      _ ≤ 3 - 3 / ((m + 1 : ℕ) : ℝ) := by
          push_cast
          have h1 : (0 : ℝ) < (m : ℝ) := by linarith
          have h2 : (0 : ℝ) < (m : ℝ) + 1 := by linarith
          have hsimp : (m : ℝ) + 1 - 1 = (m : ℝ) := by ring
          rw [hsimp]
          have : (3 : ℝ) - 3 / ((m : ℝ) + 1) -
              (1 + 1 / (((m : ℝ) + 1) * (m : ℝ))) * (3 - 3 / (m : ℝ)) =
              3 / (((m : ℝ) + 1) * (m : ℝ) ^ 2) := by
            field_simp; ring
          have hnn : (0 : ℝ) ≤ 3 / (((m : ℝ) + 1) * (m : ℝ) ^ 2) := by positivity
          linarith

lemma sum_inv_totient_le (X : ℕ) (hX : 1 ≤ X) :
    ∑ n ∈ Finset.Icc 1 X, (n : ℝ) / (n.totient : ℝ) ≤ 3 * (X : ℝ) := by
  have h1 : ∑ n ∈ Finset.Icc 1 X, (n : ℝ) / (n.totient : ℝ) =
      ∑ d ∈ (Finset.Icc 1 X).filter Squarefree,
        ((Finset.Icc 1 X).filter (fun n => d ∣ n)).card / (d.totient : ℝ) := by
    calc ∑ n ∈ Finset.Icc 1 X, (n : ℝ) / (n.totient : ℝ)
        = ∑ n ∈ Finset.Icc 1 X, ∑ d ∈ n.divisors.filter Squarefree, (1 : ℝ) / (d.totient : ℝ) := by
          refine Finset.sum_congr rfl fun n hn => ?_
          exact sum_sqfree_inv_totient_eq n (Finset.mem_Icc.mp hn).1
      _ = ∑ n ∈ Finset.Icc 1 X, ∑ d ∈ (Finset.Icc 1 X).filter Squarefree,
            if d ∣ n then (1 : ℝ) / (d.totient : ℝ) else 0 := by
          refine Finset.sum_congr rfl fun n hn => ?_
          rw [← Finset.sum_filter]
          congr 1; ext d
          simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc] at hn ⊢
          constructor
          · rintro ⟨⟨hd, _⟩, hsq⟩
            exact ⟨⟨⟨Nat.pos_of_dvd_of_pos hd hn.1, le_trans (Nat.le_of_dvd hn.1 hd) hn.2⟩, hsq⟩, hd⟩
          · rintro ⟨⟨_, hsq⟩, hd⟩
            exact ⟨⟨hd, by omega⟩, hsq⟩
      _ = ∑ d ∈ (Finset.Icc 1 X).filter Squarefree,
            ∑ n ∈ Finset.Icc 1 X, if d ∣ n then (1 : ℝ) / (d.totient : ℝ) else 0 :=
          Finset.sum_comm
      _ = ∑ d ∈ (Finset.Icc 1 X).filter Squarefree,
            ((Finset.Icc 1 X).filter (fun n => d ∣ n)).card / (d.totient : ℝ) := by
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one_div]
  have hcard_dvd : ∀ d : ℕ, 1 ≤ d →
      (((Finset.Icc 1 X).filter (fun n => d ∣ n)).card : ℝ) ≤ (X : ℝ) / (d : ℝ) := by
    intro d hd
    have hnat : ((Finset.Icc 1 X).filter (fun n => d ∣ n)).card ≤ X / d := by
      have hcard_le : ((Finset.Icc 1 X).filter (fun n => d ∣ n)).card ≤ (Finset.Icc 1 (X / d)).card := by
        refine Finset.card_le_card_of_injOn (fun n => n / d) ?_ ?_
        · intro n hn
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hn ⊢
          exact ⟨Nat.div_pos (Nat.le_of_dvd hn.1.1 hn.2) hd, Nat.div_le_div_right hn.1.2⟩
        · intro a ha b hb hab
          dsimp only at hab
          simp only [Finset.mem_coe, Finset.mem_filter] at ha hb
          rw [← Nat.div_mul_cancel ha.2, ← Nat.div_mul_cancel hb.2, hab]
      simpa using hcard_le
    have hd_r : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    rw [le_div_iff₀ hd_r]
    have := Nat.div_mul_le_self X d
    exact_mod_cast le_trans (Nat.mul_le_mul_right d hnat) this
  have hsq_bound : ∑ d ∈ (Finset.Icc 1 X).filter Squarefree, (1 : ℝ) / ((d : ℝ) * (d.totient : ℝ)) ≤
      ∏ k ∈ Finset.Icc 2 (max 2 X), (1 + (1 : ℝ) / ((k : ℝ) * ((k : ℝ) - 1))) := by
    set S := Finset.Icc 2 (max 2 X)
    have hprod_exp : ∏ k ∈ S, (1 + (1 : ℝ) / ((k : ℝ) * ((k : ℝ) - 1))) =
        ∑ T ∈ S.powerset, ∏ k ∈ T, (1 : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) := by
      have hcomm : ∏ k ∈ S, (1 + (1 : ℝ) / ((k : ℝ) * ((k : ℝ) - 1))) =
          ∏ k ∈ S, ((1 : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) + 1) :=
        Finset.prod_congr rfl fun k _ => add_comm _ _
      rw [hcomm, Finset.prod_add]
      refine Finset.sum_congr rfl fun T _ => by simp
    rw [hprod_exp]
    have hphi_prod : ∀ T : Finset ℕ, (∀ p ∈ T, p.Prime) →
        (∏ p ∈ T, p).totient = ∏ p ∈ T, (p - 1) := by
      intro T
      induction T using Finset.cons_induction with
      | empty => intro _; simp
      | cons p T hp ih =>
        intro hall
        have hp' : p.Prime := hall p (Finset.mem_cons_self p T)
        have hT : ∀ q ∈ T, q.Prime := fun q hq => hall q (Finset.mem_cons_of_mem hq)
        have hcop : Nat.Coprime p (∏ q ∈ T, q) := by
          refine Nat.Coprime.prod_right fun q hq => ?_
          have hq' : q.Prime := hT q hq
          have hne : p ≠ q := fun heq => hp (heq ▸ hq)
          exact (hp'.coprime_iff_not_dvd).mpr fun hd => hne ((Nat.prime_dvd_prime_iff_eq hp' hq').mp hd)
        rw [Finset.prod_cons, Finset.prod_cons, Nat.totient_mul hcop, Nat.totient_prime hp', ih hT]
    have hterm : ∀ d ∈ (Finset.Icc 1 X).filter Squarefree,
        (1 : ℝ) / ((d : ℝ) * (d.totient : ℝ)) =
        ∏ p ∈ d.primeFactors, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
      intro d hd
      simp only [Finset.mem_filter, Finset.mem_Icc] at hd
      have hd_eq : d = ∏ p ∈ d.primeFactors, p :=
        (Nat.prod_primeFactors_of_squarefree hd.2).symm
      have hphi_eq : (d.totient : ℝ) = ∏ p ∈ d.primeFactors, ((p : ℝ) - 1) := by
        calc (d.totient : ℝ) = (((∏ p ∈ d.primeFactors, p).totient : ℕ) : ℝ) := by rw [← hd_eq]
          _ = ((∏ p ∈ d.primeFactors, (p - 1) : ℕ) : ℝ) := by
              rw [hphi_prod _ (fun p hp => Nat.prime_of_mem_primeFactors hp)]
          _ = ∏ p ∈ d.primeFactors, ((p - 1 : ℕ) : ℝ) := Nat.cast_prod _ _
          _ = ∏ p ∈ d.primeFactors, ((p : ℝ) - 1) := by
              refine Finset.prod_congr rfl fun p hp => ?_
              rw [Nat.cast_sub (le_of_lt (Nat.prime_of_mem_primeFactors hp).one_lt), Nat.cast_one]
      have hd_r : (d : ℝ) = ∏ p ∈ d.primeFactors, (p : ℝ) := by
        calc (d : ℝ) = ((∏ p ∈ d.primeFactors, p : ℕ) : ℝ) := by rw [← hd_eq]
          _ = ∏ p ∈ d.primeFactors, (p : ℝ) := Nat.cast_prod _ _
      rw [hphi_eq, hd_r, ← Finset.prod_mul_distrib, one_div, ← Finset.prod_inv_distrib]
      refine Finset.prod_congr rfl fun p _ => by rw [one_div]
    have hsub : ∑ d ∈ (Finset.Icc 1 X).filter Squarefree,
        ∏ p ∈ d.primeFactors, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤
        ∑ T ∈ S.powerset, ∏ k ∈ T, (1 : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) := by
      have himg_sub : ((Finset.Icc 1 X).filter Squarefree).image Nat.primeFactors ⊆ S.powerset := by
        intro T hT
        rcases Finset.mem_image.mp hT with ⟨d, hd, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_Icc] at hd
        rw [Finset.mem_powerset]
        intro p hp
        simp only [S, Finset.mem_Icc]
        refine ⟨(Nat.prime_of_mem_primeFactors hp).two_le,
          le_trans (le_trans (Nat.le_of_mem_primeFactors hp) hd.1.2) (le_max_right _ _)⟩
      calc ∑ d ∈ (Finset.Icc 1 X).filter Squarefree,
              ∏ p ∈ d.primeFactors, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))
          = ∑ T ∈ ((Finset.Icc 1 X).filter Squarefree).image Nat.primeFactors,
              ∏ k ∈ T, (1 : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) := by
            symm
            refine Finset.sum_image fun a ha b hb hab => ?_
            simp only [Finset.mem_coe, Finset.mem_filter] at ha hb
            rw [← Nat.prod_primeFactors_of_squarefree ha.2,
              ← Nat.prod_primeFactors_of_squarefree hb.2, hab]
        _ ≤ ∑ T ∈ S.powerset, ∏ k ∈ T, (1 : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg himg_sub ?_
            intro T hT _
            refine Finset.prod_nonneg fun k hk => ?_
            have hkS : k ∈ S := Finset.mem_powerset.mp hT hk
            have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hkS).1
            have : (0 : ℝ) < (k : ℝ) - 1 := by linarith
            positivity
    exact le_of_eq_of_le (Finset.sum_congr rfl hterm) hsub
  calc ∑ n ∈ Finset.Icc 1 X, (n : ℝ) / (n.totient : ℝ)
      = ∑ d ∈ (Finset.Icc 1 X).filter Squarefree,
          ((Finset.Icc 1 X).filter (fun n => d ∣ n)).card / (d.totient : ℝ) := h1
    _ ≤ ∑ d ∈ (Finset.Icc 1 X).filter Squarefree,
          (X : ℝ) / ((d : ℝ) * (d.totient : ℝ)) := by
        refine Finset.sum_le_sum fun d hd => ?_
        have hd1 : 1 ≤ d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
        have hcd := hcard_dvd d hd1
        have hphi_pos : (0 : ℝ) < (d.totient : ℝ) := by
          exact_mod_cast Nat.totient_pos.mpr (by omega)
        calc (((Finset.Icc 1 X).filter (fun n => d ∣ n)).card : ℝ) / (d.totient : ℝ)
            ≤ ((X : ℝ) / (d : ℝ)) / (d.totient : ℝ) := by gcongr
          _ = (X : ℝ) / ((d : ℝ) * (d.totient : ℝ)) := by rw [div_div]
    _ = (X : ℝ) * ∑ d ∈ (Finset.Icc 1 X).filter Squarefree,
          (1 : ℝ) / ((d : ℝ) * (d.totient : ℝ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun d _ => by ring
    _ ≤ (X : ℝ) * ∏ k ∈ Finset.Icc 2 (max 2 X), (1 + (1 : ℝ) / ((k : ℝ) * ((k : ℝ) - 1))) := by
        gcongr
    _ ≤ (X : ℝ) * (3 - 3 / ((max 2 X : ℕ) : ℝ)) := by
        gcongr
        exact prod_one_add_inv_pred_le (max 2 X) (le_max_left _ _)
    _ ≤ 3 * (X : ℝ) := by
        have hm_pos : (0 : ℝ) < ((max 2 X : ℕ) : ℝ) := by exact_mod_cast lt_of_lt_of_le (by norm_num) (le_max_left 2 X)
        have : (0 : ℝ) ≤ 3 / ((max 2 X : ℕ) : ℝ) := by positivity
        nlinarith

/-! ## Section 3: Lemma 2 (Density-1 decay of `FUp/φ`, pointwise decay of `FUp/σ`) -/

def HasDensityOneDecay (g : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    Tendsto (fun X : ℕ => (((Finset.Icc 1 X).filter (fun n => ε < |g n|)).card : ℝ) / (X : ℝ))
      atTop (nhds 0)

lemma hasDensityOneDecay_of_ge_totient {f : ℕ → ℝ} (hf : ∀ n : ℕ, 1 ≤ n → (n.totient : ℝ) ≤ f n) :
    HasDensityOneDecay (fun n => (FUp n : ℝ) / f n) := by
  intro ε hε
  rw [Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨N0, hN0⟩ := tendsto_atTop_atTop.mp tendsto_M_atTop (Nat.ceil (12 / (ε * δ)) + 1)
  refine ⟨max 4 (max (N0 * N0) ((Nat.ceil (2 / δ) + 1) * (Nat.ceil (2 / δ) + 1))), fun X hX => ?_⟩
  have hX4 : 4 ≤ X := le_trans (le_max_left _ _) hX
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hX_N0 : N0 * N0 ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hX
  have hX_d : (Nat.ceil (2 / δ) + 1) * (Nat.ceil (2 / δ) + 1) ≤ X :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hX
  set s := Nat.sqrt X
  have hs_ge_N0 : N0 ≤ s + 1 := by
    have : N0 ≤ s := by rw [Nat.le_sqrt]; exact hX_N0
    omega
  have hMs : 12 / (ε * δ) ≤ (M (s + 1) : ℝ) := by
    have h1 := hN0 (s + 1) hs_ge_N0
    have h2 : Nat.ceil (12 / (ε * δ)) ≤ M (s + 1) := by omega
    exact le_trans (Nat.le_ceil _) (by exact_mod_cast h2)
  have hMs_pos : (0 : ℝ) < (M (s + 1) : ℝ) := by exact_mod_cast M_pos (s + 1)
  have hbad_le : (((Finset.Icc 1 X).filter (fun n => ε < |(FUp n : ℝ) / f n|)).card : ℝ) ≤
      (s : ℝ) + (6 * (X : ℝ)) / (ε * (M (s + 1) : ℝ)) := by
    set A := (Finset.Icc 1 X).filter (fun n => ε < |(FUp n : ℝ) / f n|)
    set A1 := A.filter (fun n => n ≤ s)
    set A2 := A.filter (fun n => s < n)
    have hsplit : A.card ≤ A1.card + A2.card := by
      have : A ⊆ A1 ∪ A2 := fun n hn => by
        by_cases h : n ≤ s
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hn, h⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hn, by omega⟩)
      exact le_trans (Finset.card_le_card this) (Finset.card_union_le _ _)
    have hA1 : A1.card ≤ s := by
      have : A1 ⊆ Finset.Icc 1 s := fun n hn => by
        simp only [A1, A, Finset.mem_filter, Finset.mem_Icc] at hn ⊢
        exact ⟨hn.1.1.1, hn.2⟩
      exact le_trans (Finset.card_le_card this) (by simp)
    have hA2 : (A2.card : ℝ) * (ε * (M (s + 1) : ℝ)) ≤ 6 * (X : ℝ) := by
      have hterm : ∀ n ∈ A2, ε * (M (s + 1) : ℝ) ≤ 2 * ((n : ℝ) / (n.totient : ℝ)) := by
        intro n hn
        simp only [A2, A, Finset.mem_filter, Finset.mem_Icc] at hn
        have hn1 : 1 ≤ n := hn.1.1.1
        have hphi_pos : (0 : ℝ) < (n.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hn1
        have hf_pos : (0 : ℝ) < f n := lt_of_lt_of_le hphi_pos (hf n hn1)
        have hgt : ε < (FUp n : ℝ) / f n := by
          have := hn.1.2
          rwa [abs_of_nonneg (by positivity)] at this
        have hMn : M (s + 1) ≤ M n := M_mono (by omega)
        have hFup_ub : (FUp n : ℝ) ≤ 2 * (n : ℝ) / (M (s + 1) : ℝ) := by
          refine le_trans (FUp_le_two_x_div_M n) ?_
          gcongr
        have h1 : ε < 2 * (n : ℝ) / ((M (s + 1) : ℝ) * (n.totient : ℝ)) := by
          calc ε < (FUp n : ℝ) / f n := hgt
            _ ≤ (FUp n : ℝ) / (n.totient : ℝ) := by gcongr; exact hf n hn1
            _ ≤ (2 * (n : ℝ) / (M (s + 1) : ℝ)) / (n.totient : ℝ) := by gcongr
            _ = 2 * (n : ℝ) / ((M (s + 1) : ℝ) * (n.totient : ℝ)) := by rw [div_div]
        have h2 : ε * (M (s + 1) : ℝ) < 2 * ((n : ℝ) / (n.totient : ℝ)) := by
          rw [lt_div_iff₀ (mul_pos hMs_pos hphi_pos)] at h1
          rw [mul_div_assoc', lt_div_iff₀ hphi_pos]
          linarith
        exact le_of_lt h2
      calc (A2.card : ℝ) * (ε * (M (s + 1) : ℝ))
          = ∑ _n ∈ A2, ε * (M (s + 1) : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ n ∈ A2, 2 * ((n : ℝ) / (n.totient : ℝ)) := Finset.sum_le_sum hterm
        _ ≤ ∑ n ∈ Finset.Icc 1 X, 2 * ((n : ℝ) / (n.totient : ℝ)) := by
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro n hn
              simp only [A2, A, Finset.mem_filter] at hn
              exact hn.1.1
            · intro n _ _; positivity
        _ = 2 * ∑ n ∈ Finset.Icc 1 X, (n : ℝ) / (n.totient : ℝ) := by rw [Finset.mul_sum]
        _ ≤ 2 * (3 * (X : ℝ)) := by gcongr; exact sum_inv_totient_le X (by omega)
        _ = 6 * (X : ℝ) := by ring
    have hA2' : (A2.card : ℝ) ≤ (6 * (X : ℝ)) / (ε * (M (s + 1) : ℝ)) := by
      rw [le_div_iff₀ (mul_pos hε hMs_pos)]; exact hA2
    calc (A.card : ℝ) ≤ (A1.card : ℝ) + (A2.card : ℝ) := by exact_mod_cast hsplit
      _ ≤ (s : ℝ) + (6 * (X : ℝ)) / (ε * (M (s + 1) : ℝ)) := by
          have : (A1.card : ℝ) ≤ (s : ℝ) := by exact_mod_cast hA1
          linarith
  have hs_div : (s : ℝ) / (X : ℝ) < δ / 2 := by
    have hce : (2 / δ) ≤ (Nat.ceil (2 / δ) : ℝ) := Nat.le_ceil _
    have hs_pos : (Nat.ceil (2 / δ) : ℝ) < (s : ℝ) := by
      have : Nat.ceil (2 / δ) < s := by
        have hle : Nat.ceil (2 / δ) + 1 ≤ s := by
          rw [Nat.le_sqrt]; exact hX_d
        omega
      exact_mod_cast this
    have hs2 : s * s ≤ X := Nat.sqrt_le X
    have hs2_r : (s : ℝ) * (s : ℝ) ≤ (X : ℝ) := by exact_mod_cast hs2
    have h2s : 2 / δ < (s : ℝ) := lt_of_le_of_lt hce hs_pos
    rw [div_lt_iff₀ hXpos]
    have hsr : (0 : ℝ) < (s : ℝ) := by
      have : 0 < 2 / δ := by positivity
      linarith
    have : 2 * (s : ℝ) < δ * (s : ℝ) * (s : ℝ) := by
      have : 2 < δ * (s : ℝ) := by rwa [div_lt_iff₀ hδ, mul_comm] at h2s
      nlinarith
    nlinarith
  have hsec_div : 6 / (ε * (M (s + 1) : ℝ)) ≤ δ / 2 := by
    rw [div_le_iff₀ (mul_pos hε hMs_pos)]
    have : 12 ≤ (M (s + 1) : ℝ) * (ε * δ) := by rwa [div_le_iff₀ (mul_pos hε hδ)] at hMs
    nlinarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  calc (((Finset.Icc 1 X).filter (fun n => ε < |(FUp n : ℝ) / f n|)).card : ℝ) / (X : ℝ)
      ≤ ((s : ℝ) + (6 * (X : ℝ)) / (ε * (M (s + 1) : ℝ))) / (X : ℝ) := by gcongr
    _ = (s : ℝ) / (X : ℝ) + 6 / (ε * (M (s + 1) : ℝ)) := by field_simp
    _ < δ / 2 + δ / 2 := by linarith
    _ = δ := by ring

lemma pointwise_decay_of_ge_id {f : ℕ → ℝ} (hf : ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ f n) :
    Tendsto (fun n : ℕ => (FUp n : ℝ) / f n) atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp tendsto_M_atTop (Nat.ceil (2 / ε) + 1)
  refine ⟨max 1 N, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
  have hnN : N ≤ n := le_trans (le_max_right _ _) hn
  have hfn_pos : (0 : ℝ) < f n := lt_of_lt_of_le (by exact_mod_cast hn1) (hf n hn1)
  have hMn_pos : (0 : ℝ) < (M n : ℝ) := by exact_mod_cast M_pos n
  have hMn : 2 / ε < (M n : ℝ) := by
    have h1 := hN n hnN
    have : Nat.ceil (2 / ε) < M n := by omega
    exact lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast this)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  calc (FUp n : ℝ) / f n
      ≤ (FUp n : ℝ) / (n : ℝ) := by gcongr; exact hf n hn1
    _ ≤ (2 * (n : ℝ) / (M n : ℝ)) / (n : ℝ) := by gcongr; exact FUp_le_two_x_div_M n
    _ = 2 / (M n : ℝ) := by
        have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
        field_simp
    _ < ε := by
        rw [div_lt_iff₀ hMn_pos]
        rw [div_lt_iff₀ hε] at hMn
        linarith

/-! ## Section 4: Lemma 4 (`L¹` periodic truncation) and Lemma 5 (overlap `≤ 12`) -/

def HasBoundedDivisorRep (f : ℕ → ℝ) (c : ℕ → ℝ) (K : ℝ) : Prop :=
  0 ≤ K ∧ (∀ n : ℕ, 1 ≤ n → 0 ≤ f n) ∧
  (∀ d : ℕ, 1 ≤ d → |c d| ≤ K) ∧
  (∀ n : ℕ, 1 ≤ n → f n / (n : ℝ) = ∑ d ∈ n.divisors, c d / (d : ℝ))

noncomputable def hTrunc (c : ℕ → ℝ) (y n : ℕ) : ℝ :=
  ∑ d ∈ (Finset.Icc 1 y).filter (fun d => d ∣ n), c d / (d : ℝ)

lemma hTrunc_periodic (c : ℕ → ℝ) (y n₁ n₂ : ℕ)
    (hmod : n₁ % (Finset.Icc 1 y).lcm id = n₂ % (Finset.Icc 1 y).lcm id) :
    hTrunc c y n₁ = hTrunc c y n₂ := by
  unfold hTrunc
  congr 1; ext d
  simp only [Finset.mem_filter]
  refine and_congr_right fun hd => ?_
  have hdvd : d ∣ (Finset.Icc 1 y).lcm id := Finset.dvd_lcm hd
  have h1 : d ∣ n₁ ↔ d ∣ n₁ % (Finset.Icc 1 y).lcm id := by
    rw [Nat.dvd_mod_iff hdvd]
  have h2 : d ∣ n₂ ↔ d ∣ n₂ % (Finset.Icc 1 y).lcm id := by
    rw [Nat.dvd_mod_iff hdvd]
  rw [h1, h2, hmod]

lemma sum_inv_sq_tail_le (y X : ℕ) (hy : 1 ≤ y) :
    ∑ d ∈ Finset.Ioc y X, (1 : ℝ) / ((d : ℝ) ^ 2) ≤ (1 : ℝ) / (y : ℝ) := by
  by_cases hle : X ≤ y
  · have hemp : Finset.Ioc y X = ∅ := Finset.Ioc_eq_empty_of_le hle
    rw [hemp, Finset.sum_empty]
    positivity
  · push Not at hle
    have htele : ∀ m : ℕ, y ≤ m →
        ∑ d ∈ Finset.Ioc y m, (1 : ℝ) / ((d : ℝ) ^ 2) ≤ (1 : ℝ) / (y : ℝ) - (1 : ℝ) / (m : ℝ) := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => simp
      | succ m hm ih =>
        have hIoc : Finset.Ioc y (m + 1) = insert (m + 1) (Finset.Ioc y m) := by
          ext d; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
        rw [hIoc, Finset.sum_insert (by simp)]
        have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_trans hy hm
        have hstep : (1 : ℝ) / (((m + 1 : ℕ) : ℝ) ^ 2) ≤
            (1 : ℝ) / (m : ℝ) - (1 : ℝ) / ((m + 1 : ℕ) : ℝ) := by
          push_cast
          have hpos1 : (0 : ℝ) < (m : ℝ) := by linarith
          have hpos2 : (0 : ℝ) < (m : ℝ) + 1 := by linarith
          have heq : (1 : ℝ) / (m : ℝ) - 1 / ((m : ℝ) + 1) = 1 / ((m : ℝ) * ((m : ℝ) + 1)) := by
            field_simp; ring
          rw [heq]
          gcongr
          linarith
        linarith
    have := htele X (le_of_lt hle)
    have hnn : (0 : ℝ) ≤ (1 : ℝ) / (X : ℝ) := by positivity
    linarith

lemma lemma4_L1_tail {f c : ℕ → ℝ} {K : ℝ} (hrep : HasBoundedDivisorRep f c K)
    {y X : ℕ} (hy : 1 ≤ y) (hX : 1 ≤ X) :
    ∑ n ∈ Finset.Icc 1 X, |f n / (n : ℝ) - hTrunc c y n| ≤ K * (X : ℝ) / (y : ℝ) := by
  have hpoint : ∀ n ∈ Finset.Icc 1 X,
      |f n / (n : ℝ) - hTrunc c y n| ≤
        K * ∑ d ∈ (Finset.Ioc y X).filter (fun d => d ∣ n), (1 : ℝ) / (d : ℝ) := by
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hnX : n ≤ X := (Finset.mem_Icc.mp hn).2
    have hdiff : f n / (n : ℝ) - hTrunc c y n =
        ∑ d ∈ (Finset.Ioc y X).filter (fun d => d ∣ n), c d / (d : ℝ) := by
      rw [hrep.2.2.2 n hn1]
      unfold hTrunc
      have hsub1 : (Finset.Icc 1 y).filter (fun d => d ∣ n) ⊆ n.divisors := by
        intro d hd
        simp only [Finset.mem_filter, Nat.mem_divisors] at hd ⊢
        exact ⟨hd.2, by omega⟩
      rw [← Finset.sum_sdiff hsub1]
      have hsdiff_eq : n.divisors \ (Finset.Icc 1 y).filter (fun d => d ∣ n) =
          (Finset.Ioc y X).filter (fun d => d ∣ n) := by
        ext d
        simp only [Finset.mem_sdiff, Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc,
          Finset.mem_Ioc]
        constructor
        · rintro ⟨⟨hd, _⟩, hnot⟩
          have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hd hn1
          have hdX : d ≤ X := le_trans (Nat.le_of_dvd hn1 hd) hnX
          exact ⟨⟨by by_contra hle; exact hnot ⟨⟨hd1, by omega⟩, hd⟩, hdX⟩, hd⟩
        · rintro ⟨⟨hdy, _⟩, hd⟩
          exact ⟨⟨hd, by omega⟩, fun h => by omega⟩
      rw [hsdiff_eq]; ring
    rw [hdiff]
    calc |∑ d ∈ (Finset.Ioc y X).filter (fun d => d ∣ n), c d / (d : ℝ)|
        ≤ ∑ d ∈ (Finset.Ioc y X).filter (fun d => d ∣ n), |c d / (d : ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ d ∈ (Finset.Ioc y X).filter (fun d => d ∣ n), K * ((1 : ℝ) / (d : ℝ)) := by
          refine Finset.sum_le_sum fun d hd => ?_
          have hd1 : 1 ≤ d := by
            have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hd).1).1; omega
          rw [abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (d : ℝ)), mul_one_div]
          gcongr
          exact hrep.2.2.1 d hd1
      _ = K * ∑ d ∈ (Finset.Ioc y X).filter (fun d => d ∣ n), (1 : ℝ) / (d : ℝ) := by
          rw [Finset.mul_sum]
  calc ∑ n ∈ Finset.Icc 1 X, |f n / (n : ℝ) - hTrunc c y n|
      ≤ ∑ n ∈ Finset.Icc 1 X,
          K * ∑ d ∈ (Finset.Ioc y X).filter (fun d => d ∣ n), (1 : ℝ) / (d : ℝ) :=
        Finset.sum_le_sum hpoint
    _ = K * ∑ n ∈ Finset.Icc 1 X,
          ∑ d ∈ Finset.Ioc y X, if d ∣ n then (1 : ℝ) / (d : ℝ) else 0 := by
        rw [← Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun n _ => by rw [Finset.sum_filter]
    _ = K * ∑ d ∈ Finset.Ioc y X,
          ((Finset.Icc 1 X).filter (fun n => d ∣ n)).card / (d : ℝ) := by
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one_div]
    _ ≤ K * ∑ d ∈ Finset.Ioc y X, (X : ℝ) / ((d : ℝ) ^ 2) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun d hd => ?_) hrep.1
        have hd1 : 1 ≤ d := by have := (Finset.mem_Ioc.mp hd).1; omega
        have hnat : ((Finset.Icc 1 X).filter (fun n => d ∣ n)).card ≤ X / d := by
          have hcard_le : ((Finset.Icc 1 X).filter (fun n => d ∣ n)).card ≤ (Finset.Icc 1 (X / d)).card := by
            refine Finset.card_le_card_of_injOn (fun n => n / d) ?_ ?_
            · intro n hn
              simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hn ⊢
              exact ⟨Nat.div_pos (Nat.le_of_dvd hn.1.1 hn.2) hd1, Nat.div_le_div_right hn.1.2⟩
            · intro a ha b hb hab
              dsimp only at hab
              simp only [Finset.mem_coe, Finset.mem_filter] at ha hb
              rw [← Nat.div_mul_cancel ha.2, ← Nat.div_mul_cancel hb.2, hab]
          simpa using hcard_le
        have hd_r : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
        have hcd : (((Finset.Icc 1 X).filter (fun n => d ∣ n)).card : ℝ) ≤ (X : ℝ) / (d : ℝ) := by
          rw [le_div_iff₀ hd_r]
          exact_mod_cast le_trans (Nat.mul_le_mul_right d hnat) (Nat.div_mul_le_self X d)
        calc (((Finset.Icc 1 X).filter (fun n => d ∣ n)).card : ℝ) / (d : ℝ)
            ≤ ((X : ℝ) / (d : ℝ)) / (d : ℝ) := by gcongr
          _ = (X : ℝ) / ((d : ℝ) ^ 2) := by rw [div_div, pow_two]
    _ = K * (X : ℝ) * ∑ d ∈ Finset.Ioc y X, (1 : ℝ) / ((d : ℝ) ^ 2) := by
        rw [mul_assoc]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun d _ => by ring
    _ ≤ K * (X : ℝ) * ((1 : ℝ) / (y : ℝ)) := by
        have hK := hrep.1
        gcongr
        exact sum_inv_sq_tail_le y X hy
    _ = K * (X : ℝ) / (y : ℝ) := by ring

/-- Generalized Lemma 5: overlap `≤ 12` for ALL `x ≥ 48` and ALL real `F0 x ≤ h ≤ x`. -/
lemma lemma5_overlap_le_12 {x : ℕ} (hx : 48 ≤ x) {h : ℝ}
    (hh_lo : (F0 x : ℝ) ≤ h) (hh_hi : h ≤ (x : ℝ)) (α : ℝ) :
    ((Finset.Icc 1 (Nat.floor ((x : ℝ) / h) + 1)).filter (fun j : ℕ =>
      (x : ℝ) / (((j : ℝ) + 1) * h) - 1 - 1 / (M x : ℝ) ≤ α ∧
      α ≤ ((x : ℝ) + h) / ((j : ℝ) * h) - 1 + 1 / (M x : ℝ))).card ≤ 12 := by
  set m := Nat.floor ((x : ℝ) / h) + 1
  set S := (Finset.Icc 1 m).filter (fun j : ℕ =>
      (x : ℝ) / (((j : ℝ) + 1) * h) - 1 - 1 / (M x : ℝ) ≤ α ∧
      α ≤ ((x : ℝ) + h) / ((j : ℝ) * h) - 1 + 1 / (M x : ℝ))
  by_cases hS : S = ∅
  · rw [hS]; simp
  · have hne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS
    set j1 := S.min' hne
    set j2 := S.max' hne
    have hj1 : j1 ∈ S := Finset.min'_mem S hne
    have hj2 : j2 ∈ S := Finset.max'_mem S hne
    have hsub : S ⊆ Finset.Icc j1 j2 := fun j hj =>
      Finset.mem_Icc.mpr ⟨Finset.min'_le S j hj, Finset.le_max' S j hj⟩
    have hcard_le : S.card ≤ j2 - j1 + 1 := by
      calc S.card ≤ (Finset.Icc j1 j2).card := Finset.card_le_card hsub
        _ = j2 + 1 - j1 := Nat.card_Icc j1 j2
        _ ≤ j2 - j1 + 1 := by
            have := Finset.min'_le S j2 hj2; omega
    have hgap : j2 - j1 ≤ 11 := by
      have hm_r : (0 : ℝ) < (M x : ℝ) := by exact_mod_cast M_pos x
      have hx_r : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
      have hh_pos : 0 < h := lt_of_lt_of_le (by exact_mod_cast (show 0 < F0 x by have := (lemma3_bounds hx).1; omega)) hh_lo
      have hxm : (x : ℝ) / (M x : ℝ) ≤ (25 / 24 : ℝ) * h :=
        le_trans (lemma3_bounds hx).2.2.2 (by gcongr)
      by_cases heq : j2 ≤ j1
      · omega
      · push Not at heq
        have h1_mem := Finset.mem_filter.mp hj1
        have h2_mem := Finset.mem_filter.mp hj2
        have hj1_le : (j1 : ℝ) + 1 ≤ (m : ℝ) := by
          have : j1 + 1 ≤ m := by
            have := (Finset.mem_Icc.mp h2_mem.1).2; omega
          exact_mod_cast this
        have hj2_le : (j2 : ℝ) ≤ (m : ℝ) := by
          exact_mod_cast (Finset.mem_Icc.mp h2_mem.1).2
        have hm_mul_le : (m : ℝ) * h ≤ 2 * (x : ℝ) := by
          have hfl : (Nat.floor ((x : ℝ) / h) : ℝ) ≤ (x : ℝ) / h :=
            Nat.floor_le (by positivity)
          have hfl' : (Nat.floor ((x : ℝ) / h) : ℝ) * h ≤ (x : ℝ) :=
            (le_div_iff₀ hh_pos).mp hfl
          have hm_cast : (m : ℝ) = (Nat.floor ((x : ℝ) / h) : ℝ) + 1 := by exact_mod_cast rfl
          rw [hm_cast]; linarith
        have hA_pos : 0 < ((j1 : ℝ) + 1) * h := by positivity
        have hB_pos : 0 < (j2 : ℝ) * h := by
          have : 1 ≤ j2 := (Finset.mem_Icc.mp h2_mem.1).1
          positivity
        have hA_ub : ((j1 : ℝ) + 1) * h ≤ 2 * (x : ℝ) :=
          le_trans (mul_le_mul_of_nonneg_right hj1_le (le_of_lt hh_pos)) hm_mul_le
        have hB_ub : (j2 : ℝ) * h ≤ 2 * (x : ℝ) :=
          le_trans (mul_le_mul_of_nonneg_right hj2_le (le_of_lt hh_pos)) hm_mul_le
        have hineq : (x : ℝ) / (((j1 : ℝ) + 1) * h) - ((x : ℝ) + h) / ((j2 : ℝ) * h) ≤
            2 / (M x : ℝ) := by
          have h1 := h1_mem.2.1
          have h2 := h2_mem.2.2
          have hsub : 2 / (M x : ℝ) = 1 / (M x : ℝ) + 1 / (M x : ℝ) := by ring
          linarith
        have hmul_ineq :
            (x : ℝ) * ((j2 : ℝ) * h) - ((x : ℝ) + h) * (((j1 : ℝ) + 1) * h) ≤
            (2 / (M x : ℝ)) * (((j1 : ℝ) + 1) * h) * ((j2 : ℝ) * h) := by
          have hAB := mul_le_mul_of_nonneg_right hineq (le_of_lt (mul_pos hA_pos hB_pos))
          have hA_ne : (((j1 : ℝ) + 1) * h) ≠ 0 := ne_of_gt hA_pos
          have hB_ne : ((j2 : ℝ) * h) ≠ 0 := ne_of_gt hB_pos
          have hj2_ne : (j2 : ℝ) ≠ 0 := by
            exact_mod_cast (show j2 ≠ 0 by have := (Finset.mem_Icc.mp h2_mem.1).1; omega)
          have hlhs : ((x : ℝ) / (((j1 : ℝ) + 1) * h) - ((x : ℝ) + h) / ((j2 : ℝ) * h)) *
              ((((j1 : ℝ) + 1) * h) * ((j2 : ℝ) * h)) =
              (x : ℝ) * ((j2 : ℝ) * h) - ((x : ℝ) + h) * (((j1 : ℝ) + 1) * h) := by
            field_simp [hA_ne, hB_ne, hj2_ne]
          linarith
        have hbound_rhs : (2 / (M x : ℝ)) * (((j1 : ℝ) + 1) * h) * ((j2 : ℝ) * h) ≤
            (25 / 3 : ℝ) * (x : ℝ) * h := by
          have hprod : (((j1 : ℝ) + 1) * h) * ((j2 : ℝ) * h) ≤ 4 * (x : ℝ) ^ 2 := by nlinarith
          have h2M_nn : (0 : ℝ) ≤ 2 / (M x : ℝ) := by positivity
          calc (2 / (M x : ℝ)) * (((j1 : ℝ) + 1) * h) * ((j2 : ℝ) * h)
              = (2 / (M x : ℝ)) * ((((j1 : ℝ) + 1) * h) * ((j2 : ℝ) * h)) := by ring
            _ ≤ (2 / (M x : ℝ)) * (4 * (x : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hprod h2M_nn
            _ = 8 * (x : ℝ) * ((x : ℝ) / (M x : ℝ)) := by ring
            _ ≤ 8 * (x : ℝ) * ((25 / 24 : ℝ) * h) := by gcongr
            _ = (25 / 3 : ℝ) * (x : ℝ) * h := by ring
        have hdiff_lt : ((j2 : ℝ) - (j1 : ℝ)) * (x : ℝ) * h < 12 * (x : ℝ) * h := by
          have hxh : 0 < (x : ℝ) * h := mul_pos hx_r hh_pos
          nlinarith
        have hdiff_r : (j2 : ℝ) - (j1 : ℝ) < 12 := by
          have hxh : 0 < (x : ℝ) * h := mul_pos hx_r hh_pos
          nlinarith
        have hnat_lt : j2 - j1 < 12 := by
          have hcast : ((j2 - j1 : ℕ) : ℝ) = (j2 : ℝ) - (j1 : ℝ) :=
            Nat.cast_sub (le_of_lt heq)
          have : ((j2 - j1 : ℕ) : ℝ) < ((12 : ℕ) : ℝ) := by push_cast; linarith
          exact_mod_cast this
        omega
    omega

lemma card_residue_in_half_open_le {L : ℕ} (hL : 0 < L) {a h : ℝ} (hh : 0 ≤ h) (r : ℕ) :
    (((Finset.range (Nat.floor (a + h) + 1)).filter (fun n : ℕ =>
      a ≤ (n : ℝ) ∧ (n : ℝ) < a + h ∧ n % L = r)).card : ℝ) ≤ h / (L : ℝ) + 1 := by
  set T := (Finset.range (Nat.floor (a + h) + 1)).filter (fun n : ℕ =>
      a ≤ (n : ℝ) ∧ (n : ℝ) < a + h ∧ n % L = r)
  by_cases hT : T = ∅
  · rw [hT]; simp; positivity
  · have hne : T.Nonempty := Finset.nonempty_iff_ne_empty.mpr hT
    set u := T.min' hne
    set v := T.max' hne
    have hu := Finset.mem_filter.mp (Finset.min'_mem T hne)
    have hv := Finset.mem_filter.mp (Finset.max'_mem T hne)
    have huv : u ≤ v := Finset.min'_le T v (Finset.max'_mem T hne)
    have hL_r : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
    have hcard_le : T.card ≤ (v - u) / L + 1 := by
      have hle : T.card ≤ (Finset.range ((v - u) / L + 1)).card :=
        Finset.card_le_card_of_injOn (fun n => (n - u) / L)
        (fun n hn => by
          have hn' : n ∈ T := hn
          simp only [Finset.mem_coe]
          have hsub : n - u ≤ v - u := Nat.sub_le_sub_right (Finset.le_max' T n hn') u
          exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hsub)))
        (fun n1 hn1 n2 hn2 heq => by
          dsimp only at heq
          have h1 := Finset.mem_filter.mp (Finset.mem_coe.mp hn1)
          have h2 := Finset.mem_filter.mp (Finset.mem_coe.mp hn2)
          have hu1 : u ≤ n1 := Finset.min'_le T n1 (Finset.mem_coe.mp hn1)
          have hu2 : u ≤ n2 := Finset.min'_le T n2 (Finset.mem_coe.mp hn2)
          have hd1 : L ∣ n1 - u := by
            have : n1 % L = u % L := by rw [h1.2.2.2, hu.2.2.2]
            exact (Nat.modEq_iff_dvd' hu1).mp this.symm
          have hd2 : L ∣ n2 - u := by
            have : n2 % L = u % L := by rw [h2.2.2.2, hu.2.2.2]
            exact (Nat.modEq_iff_dvd' hu2).mp this.symm
          have hsub_eq : n1 - u = n2 - u := by
            rw [← Nat.div_mul_cancel hd1, ← Nat.div_mul_cancel hd2, heq]
          omega)
      rwa [Finset.card_range] at hle
    have hvu_lt : ((v - u : ℕ) : ℝ) < h := by
      rw [Nat.cast_sub huv]
      linarith [hu.2.1, hv.2.2.1]
    have hdiv_le : (((v - u) / L : ℕ) : ℝ) ≤ h / (L : ℝ) := by
      rw [le_div_iff₀ hL_r]
      have := Nat.div_mul_le_self (v - u) L
      calc (((v - u) / L : ℕ) : ℝ) * (L : ℝ) ≤ ((v - u : ℕ) : ℝ) := by exact_mod_cast this
        _ ≤ h := le_of_lt hvu_lt
    calc (T.card : ℝ) ≤ (((v - u) / L : ℕ) : ℝ) + 1 := by exact_mod_cast hcard_le
      _ ≤ h / (L : ℝ) + 1 := by linarith

/-! ## Section 5: Theorem 1 (Master Theorem for ALL `x ≥ 48` and ALL real `h ≥ F0 x`) -/

noncomputable def countClosedPos (f : ℕ → ℝ) (x : ℕ) (h : ℝ) : ℕ :=
  ((Finset.Icc 1 (Nat.floor ((x : ℝ) + h))).filter (fun n : ℕ =>
    (x : ℝ) ≤ (n : ℝ) + f n ∧ (n : ℝ) + f n ≤ (x : ℝ) + h)).card

theorem master_window_bound {f c : ℕ → ℝ} {K : ℝ} (hrep : HasBoundedDivisorRep f c K)
    {x : ℕ} (hx : 48 ≤ x) {h : ℝ} (hh : (F0 x : ℝ) ≤ h) :
    (countClosedPos f x h : ℝ) ≤ (25 + 3 * K) * h := by
  have hK := hrep.1
  have h3 := lemma3_bounds hx
  have h24 : (24 : ℝ) ≤ (F0 x : ℝ) := by exact_mod_cast h3.1
  have hh_pos : 0 < h := by linarith
  by_cases hh_big : (x : ℝ) < h
  · have hcard : countClosedPos f x h ≤ Nat.floor ((x : ℝ) + h) := by
      unfold countClosedPos
      calc _ ≤ (Finset.Icc 1 (Nat.floor ((x : ℝ) + h))).card := Finset.card_filter_le _ _
        _ = Nat.floor ((x : ℝ) + h) := by simp
    have hfl : (Nat.floor ((x : ℝ) + h) : ℝ) ≤ (x : ℝ) + h :=
      Nat.floor_le (by positivity)
    calc (countClosedPos f x h : ℝ) ≤ (Nat.floor ((x : ℝ) + h) : ℝ) := by exact_mod_cast hcard
      _ ≤ (x : ℝ) + h := hfl
      _ ≤ 2 * h := by linarith
      _ ≤ (25 + 3 * K) * h := by nlinarith
  · push Not at hh_big
    set M_x := M x
    set y := M_x ^ 2
    set L := (Finset.Icc 1 y).lcm id
    set X := Nat.floor ((x : ℝ) + h)
    set m := Nat.floor ((x : ℝ) / h) + 1
    have hy1 : 1 ≤ y := by have := two_le_M x; simp [y]; nlinarith
    have hL_pos : 0 < L := lcm_Icc_pos y
    have hL_le_h : (L : ℝ) ≤ h := le_trans (by exact_mod_cast h3.2.2.1) hh
    have hM_pos : (0 : ℝ) < (M_x : ℝ) := by exact_mod_cast M_pos x
    have hX_le_2x : (X : ℝ) ≤ 2 * (x : ℝ) := by
      calc (X : ℝ) ≤ (x : ℝ) + h := Nat.floor_le (by positivity)
        _ ≤ 2 * (x : ℝ) := by linarith
    have hX1 : 1 ≤ X := by
      have : ((1 : ℕ) : ℝ) ≤ (x : ℝ) + h := by
        have : (48 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
        push_cast; linarith
      exact Nat.le_floor this
    set Hit := (Finset.Icc 1 X).filter (fun n : ℕ =>
      (x : ℝ) ≤ (n : ℝ) + f n ∧ (n : ℝ) + f n ≤ (x : ℝ) + h)
    set Small := Hit.filter (fun n : ℕ => (n : ℝ) < h)
    set Bad := (Finset.Icc 1 X).filter (fun n : ℕ =>
      1 / (M_x : ℝ) < |f n / (n : ℝ) - hTrunc c y n|)
    set Good := (Finset.Icc 1 m).biUnion (fun j : ℕ =>
      (Finset.range (Nat.floor (((j : ℝ) + 1) * h) + 1)).filter (fun n : ℕ =>
        (j : ℝ) * h ≤ (n : ℝ) ∧ (n : ℝ) < ((j : ℝ) + 1) * h ∧
        (x : ℝ) / (((j : ℝ) + 1) * h) - 1 - 1 / (M_x : ℝ) ≤ hTrunc c y n ∧
        hTrunc c y n ≤ ((x : ℝ) + h) / ((j : ℝ) * h) - 1 + 1 / (M_x : ℝ)))
    have hcover : Hit ⊆ Small ∪ Bad ∪ Good := by
      intro n hn
      have hn_mem := Finset.mem_filter.mp hn
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn_mem.1).1
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
      by_cases hsm : (n : ℝ) < h
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨hn, hsm⟩))
      · push Not at hsm
        by_cases hbd : 1 / (M_x : ℝ) < |f n / (n : ℝ) - hTrunc c y n|
        · exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨hn_mem.1, hbd⟩))
        · push Not at hbd
          apply Finset.mem_union_right
          rw [Finset.mem_biUnion]
          set j := Nat.floor ((n : ℝ) / h)
          have hj1 : 1 ≤ j := Nat.le_floor (by push_cast; exact (one_le_div hh_pos).mpr hsm)
          have hj_le_m : j ≤ m := by
            have hn_le_xh : (n : ℝ) ≤ (x : ℝ) + h :=
              le_trans (by exact_mod_cast (Finset.mem_Icc.mp hn_mem.1).2)
                (Nat.floor_le (by positivity))
            have : (n : ℝ) / h ≤ (x : ℝ) / h + 1 := by
              rw [div_le_iff₀ hh_pos]; linarith [div_mul_cancel₀ (x : ℝ) (ne_of_gt hh_pos)]
            have hfl := Nat.floor_le_floor this
            simpa [m, Nat.floor_add_one (by positivity : (0 : ℝ) ≤ (x : ℝ) / h)] using hfl
          have hlo : (j : ℝ) * h ≤ (n : ℝ) :=
            (le_div_iff₀ hh_pos).mp (Nat.floor_le (by positivity))
          have hhi : (n : ℝ) < ((j : ℝ) + 1) * h :=
            (div_lt_iff₀ hh_pos).mp (Nat.lt_floor_add_one ((n : ℝ) / h))
          have hfn_lo : (x : ℝ) / (((j : ℝ) + 1) * h) - 1 ≤ f n / (n : ℝ) := by
            have h1 : (x : ℝ) / (n : ℝ) - 1 ≤ f n / (n : ℝ) := by
              rw [sub_le_iff_le_add, div_le_iff₀ hn_pos]
              have := hn_mem.2.1
              field_simp; linarith
            have h2 : (x : ℝ) / (((j : ℝ) + 1) * h) ≤ (x : ℝ) / (n : ℝ) := by
              gcongr
            linarith
          have hfn_hi : f n / (n : ℝ) ≤ ((x : ℝ) + h) / ((j : ℝ) * h) - 1 := by
            have hjh_pos : 0 < (j : ℝ) * h := by positivity
            have h1 : f n / (n : ℝ) ≤ ((x : ℝ) + h) / (n : ℝ) - 1 := by
              rw [le_sub_iff_add_le, le_div_iff₀ hn_pos]
              have := hn_mem.2.2
              field_simp; linarith
            have h2 : ((x : ℝ) + h) / (n : ℝ) ≤ ((x : ℝ) + h) / ((j : ℝ) * h) := by
              gcongr
            linarith
          have habs := abs_le.mp hbd
          refine ⟨j, Finset.mem_Icc.mpr ⟨hj1, hj_le_m⟩, Finset.mem_filter.mpr ?_⟩
          refine ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor (le_of_lt hhi))),
            hlo, hhi, by linarith, by linarith⟩
    have hSmall : (Small.card : ℝ) ≤ h := by
      have : Small.card ≤ Nat.floor h := by
        have hsub : Small ⊆ Finset.Icc 1 (Nat.floor h) := by
          intro n hn
          have h1 := Finset.mem_filter.mp hn
          have h2 := Finset.mem_filter.mp h1.1
          have hn1 : 1 ≤ n := (Finset.mem_Icc.mp h2.1).1
          exact Finset.mem_Icc.mpr ⟨hn1, Nat.le_floor (le_of_lt h1.2)⟩
        exact le_trans (Finset.card_le_card hsub) (by simp)
      calc (Small.card : ℝ) ≤ (Nat.floor h : ℝ) := by exact_mod_cast this
        _ ≤ h := Nat.floor_le (le_of_lt hh_pos)
    have hBad : (Bad.card : ℝ) ≤ 3 * K * h := by
      have hmark : (Bad.card : ℝ) * (1 / (M_x : ℝ)) ≤
          ∑ n ∈ Finset.Icc 1 X, |f n / (n : ℝ) - hTrunc c y n| := by
        calc (Bad.card : ℝ) * (1 / (M_x : ℝ))
            = ∑ _n ∈ Bad, 1 / (M_x : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ n ∈ Bad, |f n / (n : ℝ) - hTrunc c y n| :=
              Finset.sum_le_sum fun n hn => le_of_lt (Finset.mem_filter.mp hn).2
          _ ≤ ∑ n ∈ Finset.Icc 1 X, |f n / (n : ℝ) - hTrunc c y n| :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                (fun _ _ _ => abs_nonneg _)
      have htail := lemma4_L1_tail hrep hy1 hX1
      have h1 : (Bad.card : ℝ) ≤ K * (X : ℝ) / (M_x : ℝ) := by
        have := le_trans hmark htail
        have hy_eq : (y : ℝ) = (M_x : ℝ) ^ 2 := by exact_mod_cast rfl
        rw [hy_eq] at this
        have hMne : (M_x : ℝ) ≠ 0 := ne_of_gt hM_pos
        have hmul := mul_le_mul_of_nonneg_right this (le_of_lt hM_pos)
        have hlhs : (Bad.card : ℝ) * (1 / (M_x : ℝ)) * (M_x : ℝ) = (Bad.card : ℝ) := by
          field_simp
        have hrhs : K * (X : ℝ) / (M_x : ℝ) ^ 2 * (M_x : ℝ) = K * (X : ℝ) / (M_x : ℝ) := by
          field_simp
        linarith
      have hxm : (x : ℝ) / (M_x : ℝ) ≤ (25 / 24 : ℝ) * h :=
        le_trans h3.2.2.2 (by gcongr)
      calc (Bad.card : ℝ) ≤ K * (X : ℝ) / (M_x : ℝ) := h1
        _ ≤ K * (2 * (x : ℝ)) / (M_x : ℝ) := by gcongr
        _ = 2 * K * ((x : ℝ) / (M_x : ℝ)) := by ring
        _ ≤ 2 * K * ((25 / 24 : ℝ) * h) := by gcongr
        _ ≤ 3 * K * h := by nlinarith
    have hGood : (Good.card : ℝ) ≤ 24 * h := by
      set Gj : ℕ → Finset ℕ := fun j =>
        (Finset.range (Nat.floor (((j : ℝ) + 1) * h) + 1)).filter (fun n : ℕ =>
          (j : ℝ) * h ≤ (n : ℝ) ∧ (n : ℝ) < ((j : ℝ) + 1) * h ∧
          (x : ℝ) / (((j : ℝ) + 1) * h) - 1 - 1 / (M_x : ℝ) ≤ hTrunc c y n ∧
          hTrunc c y n ≤ ((x : ℝ) + h) / ((j : ℝ) * h) - 1 + 1 / (M_x : ℝ))
      have h1 : (Good.card : ℝ) ≤ ∑ j ∈ Finset.Icc 1 m, ((Gj j).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
      have h2 : ∀ j ∈ Finset.Icc 1 m,
          ((Gj j).card : ℝ) ≤
            (h / (L : ℝ) + 1) *
              (((Finset.range L).filter (fun r : ℕ =>
                (x : ℝ) / (((j : ℝ) + 1) * h) - 1 - 1 / (M_x : ℝ) ≤ hTrunc c y r ∧
                hTrunc c y r ≤ ((x : ℝ) + h) / ((j : ℝ) * h) - 1 + 1 / (M_x : ℝ))).card : ℝ) := by
        intro j _
        set lo := (x : ℝ) / (((j : ℝ) + 1) * h) - 1 - 1 / (M_x : ℝ)
        set hi := ((x : ℝ) + h) / ((j : ℝ) * h) - 1 + 1 / (M_x : ℝ)
        set Rj := (Finset.range L).filter (fun r : ℕ => lo ≤ hTrunc c y r ∧ hTrunc c y r ≤ hi)
        have hGj_sub : Gj j ⊆ Rj.biUnion (fun r =>
            (Finset.range (Nat.floor ((j : ℝ) * h + h) + 1)).filter (fun n : ℕ =>
              (j : ℝ) * h ≤ (n : ℝ) ∧ (n : ℝ) < (j : ℝ) * h + h ∧ n % L = r)) := by
          intro n hn
          have hf := Finset.mem_filter.mp hn
          rw [Finset.mem_biUnion]
          refine ⟨n % L, ?_, ?_⟩
          · refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt n hL_pos), ?_⟩
            have hper : hTrunc c y (n % L) = hTrunc c y n :=
              hTrunc_periodic c y (n % L) n (Nat.mod_mod n L)
            rw [hper]; exact ⟨hf.2.2.2.1, hf.2.2.2.2⟩
          · refine Finset.mem_filter.mpr ⟨?_, hf.2.1, ?_, rfl⟩
            · simpa [add_mul, one_mul] using hf.1
            · linarith [hf.2.2.1, hf.2.1]
        have hc : ((Gj j).card : ℝ) ≤ ∑ r ∈ Rj,
            (((Finset.range (Nat.floor ((j : ℝ) * h + h) + 1)).filter (fun n : ℕ =>
              (j : ℝ) * h ≤ (n : ℝ) ∧ (n : ℝ) < (j : ℝ) * h + h ∧ n % L = r)).card : ℝ) := by
          exact_mod_cast le_trans (Finset.card_le_card hGj_sub) Finset.card_biUnion_le
        calc ((Gj j).card : ℝ)
            ≤ ∑ _r ∈ Rj, (h / (L : ℝ) + 1) :=
              le_trans hc (Finset.sum_le_sum fun r _ =>
                card_residue_in_half_open_le hL_pos (le_of_lt hh_pos) r)
          _ = (Rj.card : ℝ) * (h / (L : ℝ) + 1) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ = (h / (L : ℝ) + 1) * (Rj.card : ℝ) := mul_comm _ _
      have hswap : ∑ j ∈ Finset.Icc 1 m,
          (((Finset.range L).filter (fun r : ℕ =>
            (x : ℝ) / (((j : ℝ) + 1) * h) - 1 - 1 / (M_x : ℝ) ≤ hTrunc c y r ∧
            hTrunc c y r ≤ ((x : ℝ) + h) / ((j : ℝ) * h) - 1 + 1 / (M_x : ℝ))).card : ℝ) =
          ∑ r ∈ Finset.range L,
            (((Finset.Icc 1 m).filter (fun j : ℕ =>
              (x : ℝ) / (((j : ℝ) + 1) * h) - 1 - 1 / (M_x : ℝ) ≤ hTrunc c y r ∧
              hTrunc c y r ≤ ((x : ℝ) + h) / ((j : ℝ) * h) - 1 + 1 / (M_x : ℝ))).card : ℝ) := by
        simp_rw [Finset.card_filter, Nat.cast_sum]
        exact Finset.sum_comm
      have hL_r : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL_pos
      calc (Good.card : ℝ)
          ≤ ∑ j ∈ Finset.Icc 1 m, ((Gj j).card : ℝ) := h1
        _ ≤ ∑ j ∈ Finset.Icc 1 m, (h / (L : ℝ) + 1) *
              (((Finset.range L).filter (fun r : ℕ =>
                (x : ℝ) / (((j : ℝ) + 1) * h) - 1 - 1 / (M_x : ℝ) ≤ hTrunc c y r ∧
                hTrunc c y r ≤ ((x : ℝ) + h) / ((j : ℝ) * h) - 1 + 1 / (M_x : ℝ))).card : ℝ) :=
            Finset.sum_le_sum h2
        _ = (h / (L : ℝ) + 1) * ∑ r ∈ Finset.range L,
              (((Finset.Icc 1 m).filter (fun j : ℕ =>
                (x : ℝ) / (((j : ℝ) + 1) * h) - 1 - 1 / (M_x : ℝ) ≤ hTrunc c y r ∧
                hTrunc c y r ≤ ((x : ℝ) + h) / ((j : ℝ) * h) - 1 + 1 / (M_x : ℝ))).card : ℝ) := by
            rw [← Finset.mul_sum, hswap]
        _ ≤ (h / (L : ℝ) + 1) * ∑ _r ∈ Finset.range L, (12 : ℝ) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact Finset.sum_le_sum fun r _ => by
              exact_mod_cast lemma5_overlap_le_12 hx hh hh_big (hTrunc c y r)
        _ = (h / (L : ℝ) + 1) * (12 * (L : ℝ)) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
        _ = 12 * h + 12 * (L : ℝ) := by field_simp
        _ ≤ 24 * h := by linarith
    have hunion : Hit.card ≤ Small.card + Bad.card + Good.card := by
      calc Hit.card ≤ (Small ∪ Bad ∪ Good).card := Finset.card_le_card hcover
        _ ≤ (Small ∪ Bad).card + Good.card := Finset.card_union_le _ _
        _ ≤ Small.card + Bad.card + Good.card := by gcongr; exact Finset.card_union_le _ _
    have hunion_r : (countClosedPos f x h : ℝ) ≤ (Small.card : ℝ) + (Bad.card : ℝ) + (Good.card : ℝ) := by
      exact_mod_cast hunion
    linarith

/-! ## Section 6: Clustering predicates matching `erdosproblems.com/122` verbatim -/

/-- Clustering predicate over `x : ℕ` (all `n : ℕ`, open interval `(x, x + h)`, all `h ≥ F x`). -/
def ClustersAtNat (f : ℕ → ℝ) (F : ℕ → ℕ) : Prop :=
  ∀ C : ℝ, 0 < C → ∀ N : ℕ, ∃ x : ℕ, N ≤ x ∧ ∃ h : ℝ, (F x : ℝ) ≤ h ∧ 0 < h ∧
    C * h ≤ (((Finset.range (Nat.floor ((x : ℝ) + h) + 1)).filter (fun n : ℕ =>
      (x : ℝ) < (n : ℝ) + f n ∧ (n : ℝ) + f n < (x : ℝ) + h)).card : ℝ)

/-- Clustering predicate over `x : ℝ` (all `n : ℕ`, open interval `(x, x + h)`, all `h ≥ F x`). -/
def ClustersAtReal (f : ℕ → ℝ) (F : ℝ → ℝ) : Prop :=
  ∀ C : ℝ, 0 < C → ∀ N : ℝ, ∃ x : ℝ, N ≤ x ∧ ∃ h : ℝ, F x ≤ h ∧ 0 < h ∧
    C * h ≤ (((Finset.range (Nat.floor (x + h) + 1)).filter (fun n : ℕ =>
      x < (n : ℝ) + f n ∧ (n : ℝ) + f n < x + h)).card : ℝ)

lemma not_clustersAtNat_of_rep {f c : ℕ → ℝ} {K : ℝ} (hrep : HasBoundedDivisorRep f c K) :
    ¬ ClustersAtNat f FUp := by
  intro hcl
  obtain ⟨x, hx, h, hh, hh_pos, hge⟩ := hcl (27 + 3 * K) (by linarith [hrep.1]) 48
  have hh0 : (F0 x : ℝ) ≤ h := le_trans (by exact_mod_cast F0_le_FUp x) hh
  set S := (Finset.range (Nat.floor ((x : ℝ) + h) + 1)).filter (fun n : ℕ =>
    (x : ℝ) < (n : ℝ) + f n ∧ (n : ℝ) + f n < (x : ℝ) + h)
  have hsub : S ⊆ insert 0 ((Finset.Icc 1 (Nat.floor ((x : ℝ) + h))).filter (fun n : ℕ =>
      (x : ℝ) ≤ (n : ℝ) + f n ∧ (n : ℝ) + f n ≤ (x : ℝ) + h)) := by
    intro n hn
    by_cases h0 : n = 0
    · subst h0; exact Finset.mem_insert_self _ _
    · apply Finset.mem_insert_of_mem
      have hf := Finset.mem_filter.mp hn
      have hr : n ≤ Nat.floor ((x : ℝ) + h) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hf.1)
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hr⟩, le_of_lt hf.2.1, le_of_lt hf.2.2⟩
  have hcard : (S.card : ℝ) ≤ 1 + (countClosedPos f x h : ℝ) := by
    have hnat : S.card ≤ countClosedPos f x h + 1 :=
      le_trans (Finset.card_le_card hsub) (Finset.card_insert_le _ _)
    have hr : (S.card : ℝ) ≤ (countClosedPos f x h : ℝ) + 1 := by exact_mod_cast hnat
    linarith
  have h24 : (24 : ℝ) ≤ h := le_trans (by exact_mod_cast (lemma3_bounds hx).1) hh0
  have hbd := master_window_bound hrep hx hh0
  nlinarith

lemma not_clustersAtReal_of_rep {f c : ℕ → ℝ} {K : ℝ} (hrep : HasBoundedDivisorRep f c K) :
    ¬ ClustersAtReal f (fun x => (FUp (Nat.floor x) : ℝ)) := by
  intro hcl
  obtain ⟨x, hx, h, hh, hh_pos, hge⟩ := hcl (53 + 6 * K) (by linarith [hrep.1]) 48
  set x0 := Nat.floor x
  have hx0 : 48 ≤ x0 := Nat.le_floor hx
  have hh0 : (F0 x0 : ℝ) ≤ h + 1 := by
    have : (F0 x0 : ℝ) ≤ (FUp x0 : ℝ) := by exact_mod_cast F0_le_FUp x0
    linarith
  have h24 : (24 : ℝ) ≤ h := by
    have : (24 : ℝ) ≤ (F0 x0 : ℝ) := by exact_mod_cast (lemma3_bounds hx0).1
    have : (F0 x0 : ℝ) ≤ (FUp x0 : ℝ) := by exact_mod_cast F0_le_FUp x0
    linarith
  set S := (Finset.range (Nat.floor (x + h) + 1)).filter (fun n : ℕ =>
    x < (n : ℝ) + f n ∧ (n : ℝ) + f n < x + h)
  have hsub : S ⊆ insert 0 ((Finset.Icc 1 (Nat.floor ((x0 : ℝ) + (h + 1)))).filter (fun n : ℕ =>
      (x0 : ℝ) ≤ (n : ℝ) + f n ∧ (n : ℝ) + f n ≤ (x0 : ℝ) + (h + 1))) := by
    intro n hn
    by_cases h0 : n = 0
    · subst h0; exact Finset.mem_insert_self _ _
    · apply Finset.mem_insert_of_mem
      have hf := Finset.mem_filter.mp hn
      have hx0_le : (x0 : ℝ) ≤ x := Nat.floor_le (by linarith)
      have hx_lt : x < (x0 : ℝ) + 1 := Nat.lt_floor_add_one x
      have hfn0 : 0 ≤ f n := hrep.2.1 n (by omega)
      have hn_ub : (n : ℝ) ≤ (x0 : ℝ) + (h + 1) := by linarith [hf.2.2]
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, Nat.le_floor hn_ub⟩,
        by linarith [hf.2.1], by linarith [hf.2.2]⟩
  have hcard : (S.card : ℝ) ≤ 1 + (countClosedPos f x0 (h + 1) : ℝ) := by
    have hnat : S.card ≤ countClosedPos f x0 (h + 1) + 1 :=
      le_trans (Finset.card_le_card hsub) (Finset.card_insert_le _ _)
    have hr : (S.card : ℝ) ≤ (countClosedPos f x0 (h + 1) : ℝ) + 1 := by exact_mod_cast hnat
    linarith
  have hbd := master_window_bound hrep hx0 hh0
  nlinarith

/-! ## Section 7: Divisor representations & Theorem 2 / Corollary 3 -/

lemma totient_rep : HasBoundedDivisorRep (fun n => (n.totient : ℝ))
    (fun d => (μ d : ℝ)) 1 := by
  refine ⟨by norm_num, fun n _ => by positivity, ?_, ?_⟩
  · intro d _
    change |((μ d : ℤ) : ℝ)| ≤ 1
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
  · intro n hn
    let g1 : ArithmeticFunction ℝ :=
      ⟨fun k => if k = 0 then (0 : ℝ) else
        ∑ d ∈ k.divisors, (μ d : ℝ) * ((k / d : ℕ) : ℝ), by simp⟩
    let g2 : ArithmeticFunction ℝ :=
      ⟨fun k => if k = 0 then (0 : ℝ) else (k.totient : ℝ), by simp⟩
    have hg2 : g2.IsMultiplicative := by
      refine ⟨by simp [g2], fun {a b} hab => ?_⟩
      show g2 (a * b) = g2 a * g2 b
      by_cases ha : a = 0; · subst ha; simp [g2]
      by_cases hb : b = 0; · subst hb; simp [g2]
      simp only [g2, ArithmeticFunction.coe_mk, ha, hb, mul_ne_zero ha hb, ↓reduceIte,
        Nat.totient_mul hab, Nat.cast_mul]
    have hg1 : g1.IsMultiplicative := by
      refine ⟨by simp [g1], fun {a b} hab => ?_⟩
      show g1 (a * b) = g1 a * g1 b
      by_cases ha : a = 0; · subst ha; simp [g1]
      by_cases hb : b = 0; · subst hb; simp [g1]
      have hab0 : a * b ≠ 0 := mul_ne_zero ha hb
      simp only [g1, ArithmeticFunction.coe_mk, ha, hb, hab0, ↓reduceIte]
      rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]; rw [← Finset.sum_product']
      symm
      refine Finset.sum_bij (fun p _ => p.1 * p.2) ?_ ?_ ?_ ?_
      · intro ⟨d1, d2⟩ hp
        simp only [Finset.mem_product, Nat.mem_divisors] at hp ⊢
        exact ⟨mul_dvd_mul hp.1.1 hp.2.1, hab0⟩
      · intro ⟨d1, d2⟩ hp ⟨e1, e2⟩ hq heq
        simp only [Finset.mem_product, Nat.mem_divisors] at hp hq
        have h1 : d1 = e1 := Nat.dvd_antisymm
          ((hab.coprime_dvd_left hp.1.1 |>.coprime_dvd_right hq.2.1).dvd_of_dvd_mul_right (by rw [← heq]; exact dvd_mul_right d1 d2))
          ((hab.coprime_dvd_left hq.1.1 |>.coprime_dvd_right hp.2.1).dvd_of_dvd_mul_right (by rw [heq]; exact dvd_mul_right e1 e2))
        have h2 : d2 = e2 := by
          subst h1
          exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_dvd_of_pos hp.1.1 (Nat.pos_of_ne_zero ha)) heq
        exact Prod.ext h1 h2
      · intro d hd
        simp only [Nat.mem_divisors] at hd
        have hmul_eq : Nat.gcd d a * Nat.gcd d b = d :=
          (hab.gcd_mul d).symm.trans (Nat.gcd_eq_left hd.1)
        refine ⟨(Nat.gcd d a, Nat.gcd d b), ?_, hmul_eq⟩
        simp only [Finset.mem_product, Nat.mem_divisors]
        exact ⟨⟨Nat.gcd_dvd_right d a, ha⟩, ⟨Nat.gcd_dvd_right d b, hb⟩⟩
      · intro ⟨d1, d2⟩ hp
        simp only [Finset.mem_product, Nat.mem_divisors] at hp
        have hcop : Nat.Coprime d1 d2 :=
          hab.coprime_dvd_left hp.1.1 |>.coprime_dvd_right hp.2.1
        have hdiv : a * b / (d1 * d2) = (a / d1) * (b / d2) := by
          rw [Nat.div_mul_div_comm hp.1.1 hp.2.1]
        have hmu : (μ (d1 * d2) : ℤ) = (μ d1 : ℤ) * (μ d2 : ℤ) :=
          ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop
        rw [hdiv, hmu, Int.cast_mul, Nat.cast_mul]; ring
    have hpp : ∀ p k : ℕ, p.Prime → g2 (p ^ k) = g1 (p ^ k) := by
      intro p k hp
      have hpk0 : p ^ k ≠ 0 := pow_ne_zero k hp.ne_zero
      simp only [g1, g2, ArithmeticFunction.coe_mk, hpk0, ↓reduceIte]
      cases k with
      | zero => simp
      | succ k =>
        have hdiv_eq : (p ^ (k + 1)).divisors = (Finset.range (k + 2)).image (p ^ ·) := by
          ext d; simp only [Nat.mem_divisors, Finset.mem_image, Finset.mem_range]
          constructor
          · rintro ⟨hd, _⟩
            obtain ⟨j, hj, rfl⟩ := (Nat.dvd_prime_pow hp).mp hd
            exact ⟨j, by omega, rfl⟩
          · rintro ⟨j, hj, rfl⟩
            exact ⟨Nat.pow_dvd_pow p (by omega), hpk0⟩
        rw [hdiv_eq, Finset.sum_image (fun a _ b _ h => Nat.pow_right_injective hp.two_le h)]
        have hsum : ∑ j ∈ Finset.range (k + 2), (μ (p ^ j) : ℝ) * ((p ^ (k + 1) / p ^ j : ℕ) : ℝ) =
            (μ (p ^ 0) : ℝ) * ((p ^ (k + 1) / p ^ 0 : ℕ) : ℝ) +
            (μ (p ^ 1) : ℝ) * ((p ^ (k + 1) / p ^ 1 : ℕ) : ℝ) := by
          have hsub : ({0, 1} : Finset ℕ) ⊆ Finset.range (k + 2) := by
            intro j hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj
            rw [Finset.mem_range]; rcases hj with rfl | rfl <;> omega
          rw [← Finset.sum_subset hsub]
          · rw [Finset.sum_pair (by norm_num)]
          · intro j hj hnot
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
            have hj2 : 2 ≤ j := by omega
            have hmu0 : μ (p ^ j) = 0 :=
              ArithmeticFunction.moebius_apply_prime_pow hp (by omega : j ≠ 0) |> fun _ =>
                ArithmeticFunction.moebius_eq_zero_of_not_squarefree (by
                  intro hsq; apply hp.not_isUnit; apply hsq p
                  exact dvd_trans (show p * p ∣ p ^ 2 by rw [pow_two]) (Nat.pow_dvd_pow p hj2))
            simp [hmu0]
        rw [hsum, pow_zero, pow_one, ArithmeticFunction.moebius_apply_one,
          ArithmeticFunction.moebius_apply_prime hp, Nat.div_one,
          show p ^ (k + 1) / p = p ^ k by rw [pow_succ, Nat.mul_div_cancel _ hp.pos],
          Nat.totient_prime_pow hp (Nat.succ_pos k), Nat.succ_sub_one]
        rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub (le_of_lt hp.one_lt)]
        push_cast; ring
    have hfn : g2 = g1 :=
      (ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers g2 hg2 g1 hg1).mpr hpp
    have hsum_r : ∑ d ∈ n.divisors, (μ d : ℝ) * ((n / d : ℕ) : ℝ) = (n.totient : ℝ) := by
      have := congrArg (fun g : ArithmeticFunction ℝ => g n) hfn
      simpa [g1, g2, Nat.ne_of_gt hn] using this.symm
    change (n.totient : ℝ) / (n : ℝ) = ∑ d ∈ n.divisors, (μ d : ℝ) / (d : ℝ)
    rw [← hsum_r, Finset.sum_div]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hdvd : d ∣ n := (Nat.mem_divisors.mp hd).1
    have hd0 : (d : ℝ) ≠ 0 := by
      exact_mod_cast (show d ≠ 0 by intro h0; subst h0; simp at hd)
    have hn_r : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    rw [Nat.cast_div hdvd hd0]; field_simp

lemma sigma_one_rep : HasBoundedDivisorRep (fun n => (σ 1 n : ℝ)) (fun _ => 1) 1 := by
  refine ⟨by norm_num, fun n _ => by positivity, fun _ _ => by norm_num, ?_⟩
  intro n hn
  dsimp only
  rw [ArithmeticFunction.sigma_one_apply]
  have hn_r : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hswap : ((∑ d ∈ n.divisors, d : ℕ) : ℝ) = ∑ d ∈ n.divisors, ((n / d : ℕ) : ℝ) := by
    rw [← Nat.sum_div_divisors, Nat.cast_sum]
  rw [hswap, Finset.sum_div]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdvd : d ∣ n := (Nat.mem_divisors.mp hd).1
  have hd0 : (d : ℝ) ≠ 0 := by
    exact_mod_cast (show d ≠ 0 by intro h0; subst h0; simp at hd)
  rw [Nat.cast_div hdvd hd0]; field_simp

/-- Normalized divisor power sum `σ_k(n) / n^(k-1)`. -/
noncomputable def normSigma (k n : ℕ) : ℝ := (σ k n : ℝ) / (n : ℝ) ^ (k - 1)

lemma normSigma_rep (k : ℕ) (hk : 1 ≤ k) :
    HasBoundedDivisorRep (normSigma k) (fun d => (1 : ℝ) / (d : ℝ) ^ (k - 1)) 1 := by
  refine ⟨by norm_num, fun n _ => by unfold normSigma; positivity, ?_, ?_⟩
  · intro d hd
    have h1 : (1 : ℝ) ≤ (d : ℝ) ^ (k - 1) := by
      have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      exact one_le_pow₀ this
    rw [abs_of_nonneg (by positivity)]
    exact div_le_one_of_le₀ h1 (by positivity)
  · intro n hn
    unfold normSigma
    rw [ArithmeticFunction.sigma_apply]
    have hn_r : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    have hswap : ∑ d ∈ n.divisors, ((d ^ k : ℕ) : ℝ) =
        ∑ d ∈ n.divisors, ((n / d : ℕ) : ℝ) ^ k := by
      calc ∑ d ∈ n.divisors, ((d ^ k : ℕ) : ℝ)
          = ∑ d ∈ n.divisors, (((n / d) ^ k : ℕ) : ℝ) := by
            rw [← Nat.cast_sum, ← Nat.cast_sum]
            congr 1
            symm
            exact Finset.sum_bij (fun d _ => n / d)
              (fun d hd => Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.mem_divisors.mp hd).1,
                (Nat.mem_divisors.mp hd).2⟩)
              (fun a ha b hb hab => by
                have ha' := (Nat.mem_divisors.mp ha).1
                have hb' := (Nat.mem_divisors.mp hb).1
                have h := congrArg (n / ·) hab
                rwa [Nat.div_div_self ha' (by omega), Nat.div_div_self hb' (by omega)] at h)
              (fun d hd => ⟨n / d,
                Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.mem_divisors.mp hd).1,
                  (Nat.mem_divisors.mp hd).2⟩,
                Nat.div_div_self (Nat.mem_divisors.mp hd).1 (by omega)⟩)
              (fun _ _ => rfl)
        _ = ∑ d ∈ n.divisors, ((n / d : ℕ) : ℝ) ^ k :=
            Finset.sum_congr rfl fun _ _ => Nat.cast_pow _ _
    rw [Nat.cast_sum, hswap, div_div, Finset.sum_div]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hdvd : d ∣ n := (Nat.mem_divisors.mp hd).1
    have hd0 : (d : ℝ) ≠ 0 := by
      exact_mod_cast (show d ≠ 0 by intro h0; subst h0; simp at hd)
    rw [Nat.cast_div hdvd hd0, div_pow]
    have hpow : (n : ℝ) ^ k = (n : ℝ) ^ (k - 1) * (n : ℝ) := by
      rw [← pow_succ, Nat.sub_add_cancel hk]
    have hdpow : (d : ℝ) ^ k = (d : ℝ) ^ (k - 1) * (d : ℝ) := by
      rw [← pow_succ, Nat.sub_add_cancel hk]
    rw [hpow, hdpow]; field_simp

/-- Dedekind's psi function `ψ(n) = n * ∑_{d | n, d squarefree} 1 / d`. -/
noncomputable def dedekindPsi (n : ℕ) : ℝ :=
  (n : ℝ) * ∑ d ∈ n.divisors.filter Squarefree, (1 : ℝ) / (d : ℝ)

lemma dedekindPsi_rep :
    HasBoundedDivisorRep dedekindPsi (fun d => if Squarefree d then 1 else 0) 1 := by
  refine ⟨by norm_num, fun n _ => by unfold dedekindPsi; positivity, ?_, ?_⟩
  · intro d _
    by_cases h : Squarefree d <;> simp [h]
  · intro n hn
    unfold dedekindPsi
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    dsimp only
    rw [mul_div_cancel_left₀ _ hn0, Finset.sum_filter]
    refine Finset.sum_congr rfl fun d _ => ?_
    by_cases h : Squarefree d <;> simp [h]

/-- Theorem 2(i): Erdős `#122` fails for Euler's totient `φ` under `∀ h ≥ FUp(x)`. -/
theorem erdos_122_totient :
    Monotone FUp ∧
    Tendsto FUp atTop atTop ∧
    HasDensityOneDecay (fun n => (FUp n : ℝ) / (n.totient : ℝ)) ∧
    (∀ x : ℕ, 48 ≤ x → ∀ h : ℝ, (FUp x : ℝ) ≤ h →
      (countClosedPos (fun n => (n.totient : ℝ)) x h : ℝ) ≤ 28 * h) ∧
    ¬ ClustersAtNat (fun n => (n.totient : ℝ)) FUp ∧
    ¬ ClustersAtReal (fun n => (n.totient : ℝ)) (fun x => (FUp (Nat.floor x) : ℝ)) := by
  refine ⟨FUp_mono, tendsto_FUp_atTop,
    hasDensityOneDecay_of_ge_totient (fun _ _ => le_rfl),
    fun x hx h hh => ?_,
    not_clustersAtNat_of_rep totient_rep,
    not_clustersAtReal_of_rep totient_rep⟩
  have h := master_window_bound totient_rep hx (le_trans (by exact_mod_cast F0_le_FUp x) hh)
  linarith

/-- Theorem 2(ii): Erdős `#122` fails for `σ = σ_1` (with pointwise decay `FUp n / σ n → 0`). -/
theorem erdos_122_sigma :
    Monotone FUp ∧
    Tendsto FUp atTop atTop ∧
    Tendsto (fun n : ℕ => (FUp n : ℝ) / (σ 1 n : ℝ)) atTop (nhds 0) ∧
    (∀ x : ℕ, 48 ≤ x → ∀ h : ℝ, (FUp x : ℝ) ≤ h →
      (countClosedPos (fun n => (σ 1 n : ℝ)) x h : ℝ) ≤ 28 * h) ∧
    ¬ ClustersAtNat (fun n => (σ 1 n : ℝ)) FUp ∧
    ¬ ClustersAtReal (fun n => (σ 1 n : ℝ)) (fun x => (FUp (Nat.floor x) : ℝ)) := by
  have hge : ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ (σ 1 n : ℝ) := by
    intro n hn
    rw [ArithmeticFunction.sigma_one_apply]
    have hmem : n ∈ n.divisors := Nat.mem_divisors.mpr ⟨dvd_rfl, by omega⟩
    exact_mod_cast Finset.single_le_sum (fun d _ => Nat.zero_le d) hmem
  refine ⟨FUp_mono, tendsto_FUp_atTop,
    pointwise_decay_of_ge_id hge,
    fun x hx h hh => ?_,
    not_clustersAtNat_of_rep sigma_one_rep,
    not_clustersAtReal_of_rep sigma_one_rep⟩
  have h := master_window_bound sigma_one_rep hx (le_trans (by exact_mod_cast F0_le_FUp x) hh)
  linarith

/-- Corollary 3(a): Erdős `#122` fails for Dedekind's psi function `ψ`. -/
theorem erdos_122_dedekindPsi :
    Tendsto (fun n : ℕ => (FUp n : ℝ) / dedekindPsi n) atTop (nhds 0) ∧
    ¬ ClustersAtNat dedekindPsi FUp ∧
    ¬ ClustersAtReal dedekindPsi (fun x => (FUp (Nat.floor x) : ℝ)) := by
  have hge : ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ dedekindPsi n := by
    intro n hn
    unfold dedekindPsi
    have h1 : 1 ∈ n.divisors.filter Squarefree :=
      Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨one_dvd n, by omega⟩, squarefree_one⟩
    have hsum : (1 : ℝ) ≤ ∑ d ∈ n.divisors.filter Squarefree, (1 : ℝ) / (d : ℝ) := by
      simpa using Finset.single_le_sum (fun d _ => by positivity : ∀ d ∈ n.divisors.filter Squarefree, (0 : ℝ) ≤ 1 / (d : ℝ)) h1
    nlinarith [show (0 : ℝ) ≤ (n : ℝ) by positivity]
  exact ⟨pointwise_decay_of_ge_id hge,
    not_clustersAtNat_of_rep dedekindPsi_rep,
    not_clustersAtReal_of_rep dedekindPsi_rep⟩

/-- Corollary 3(b): Erdős `#122` fails for `σ_k(n) / n^(k-1)` for every `k ≥ 1`. -/
theorem erdos_122_sigma_k (k : ℕ) (hk : 1 ≤ k) :
    Tendsto (fun n : ℕ => (FUp n : ℝ) / normSigma k n) atTop (nhds 0) ∧
    ¬ ClustersAtNat (normSigma k) FUp ∧
    ¬ ClustersAtReal (normSigma k) (fun x => (FUp (Nat.floor x) : ℝ)) := by
  have hge : ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ normSigma k n := by
    intro n hn
    unfold normSigma
    rw [ArithmeticFunction.sigma_apply]
    have hmem : n ∈ n.divisors := Nat.mem_divisors.mpr ⟨dvd_rfl, by omega⟩
    have h1 : (n : ℝ) ^ k ≤ (∑ d ∈ n.divisors, d ^ k : ℕ) := by
      exact_mod_cast Finset.single_le_sum (fun d _ => Nat.zero_le (d ^ k)) hmem
    have hpow_pos : (0 : ℝ) < (n : ℝ) ^ (k - 1) := by positivity
    rw [le_div_iff₀ hpow_pos]
    have : (n : ℝ) * (n : ℝ) ^ (k - 1) = (n : ℝ) ^ k := by
      rw [← pow_succ', Nat.sub_add_cancel hk]
    linarith
  exact ⟨pointwise_decay_of_ge_id hge,
    not_clustersAtNat_of_rep (normSigma_rep k hk),
    not_clustersAtReal_of_rep (normSigma_rep k hk)⟩

/-! ## Section 8: Theorem 4 (Inverted-ratio closure `f(n)/F(n) → 0` a.e.) -/

lemma sum_totient_div_ge (X : ℕ) (hX : 1 ≤ X) :
    (X : ℝ) / 3 ≤ ∑ n ∈ Finset.Icc 1 X, (n.totient : ℝ) / (n : ℝ) := by
  have hcs : (∑ n ∈ Finset.Icc 1 X,
      Real.sqrt ((n.totient : ℝ) / (n : ℝ)) * Real.sqrt ((n : ℝ) / (n.totient : ℝ))) ^ 2 ≤
      (∑ n ∈ Finset.Icc 1 X, (n.totient : ℝ) / (n : ℝ)) *
      (∑ n ∈ Finset.Icc 1 X, (n : ℝ) / (n.totient : ℝ)) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc 1 X)
      (fun n => Real.sqrt ((n.totient : ℝ) / (n : ℝ)))
      (fun n => Real.sqrt ((n : ℝ) / (n.totient : ℝ)))
    refine le_trans h (le_of_eq ?_)
    congr 1
    · refine Finset.sum_congr rfl fun n _ => Real.sq_sqrt (by positivity)
    · refine Finset.sum_congr rfl fun n _ => Real.sq_sqrt (by positivity)
  have hlhs : ∑ n ∈ Finset.Icc 1 X,
      Real.sqrt ((n.totient : ℝ) / (n : ℝ)) * Real.sqrt ((n : ℝ) / (n.totient : ℝ)) = (X : ℝ) := by
    calc ∑ n ∈ Finset.Icc 1 X,
            Real.sqrt ((n.totient : ℝ) / (n : ℝ)) * Real.sqrt ((n : ℝ) / (n.totient : ℝ))
        = ∑ _n ∈ Finset.Icc 1 X, (1 : ℝ) := by
          refine Finset.sum_congr rfl fun n hn => ?_
          have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
          have h1 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
          have h2 : (n.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hn1).ne'
          rw [← Real.sqrt_mul (by positivity), div_mul_div_cancel₀ h1, div_self h2, Real.sqrt_one]
      _ = (X : ℝ) := by simp
  have hup := sum_inv_totient_le X hX
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX
  have hsum_nn : 0 ≤ ∑ n ∈ Finset.Icc 1 X, (n.totient : ℝ) / (n : ℝ) :=
    Finset.sum_nonneg fun _ _ => by positivity
  rw [hlhs] at hcs
  nlinarith

lemma card_totient_gt_sixth (X : ℕ) (hX : 1 ≤ X) :
    (X : ℝ) / 6 ≤ (((Finset.Icc 1 X).filter (fun n : ℕ => (n : ℝ) / 6 < (n.totient : ℝ))).card : ℝ) := by
  set G := (Finset.Icc 1 X).filter (fun n : ℕ => (n : ℝ) / 6 < (n.totient : ℝ))
  set B := (Finset.Icc 1 X).filter (fun n : ℕ => ¬ (n : ℝ) / 6 < (n.totient : ℝ))
  have hsplit : ∑ n ∈ Finset.Icc 1 X, (n.totient : ℝ) / (n : ℝ) =
      ∑ n ∈ G, (n.totient : ℝ) / (n : ℝ) + ∑ n ∈ B, (n.totient : ℝ) / (n : ℝ) := by
    rw [Finset.sum_filter_add_sum_filter_not]
  have hG : ∑ n ∈ G, (n.totient : ℝ) / (n : ℝ) ≤ (G.card : ℝ) := by
    calc ∑ n ∈ G, (n.totient : ℝ) / (n : ℝ)
        ≤ ∑ _n ∈ G, (1 : ℝ) := by
          refine Finset.sum_le_sum fun n hn => ?_
          exact div_le_one_of_le₀ (by exact_mod_cast Nat.totient_le n) (by positivity)
      _ = (G.card : ℝ) := by simp
  have hB : ∑ n ∈ B, (n.totient : ℝ) / (n : ℝ) ≤ (X : ℝ) / 6 := by
    calc ∑ n ∈ B, (n.totient : ℝ) / (n : ℝ)
        ≤ ∑ _n ∈ B, (1 / 6 : ℝ) := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hf := Finset.mem_filter.mp hn
          have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hf.1).1
          have hle : (n.totient : ℝ) ≤ (n : ℝ) / 6 := not_lt.mp hf.2
          rw [div_le_iff₀ hn_pos]; linarith
      _ = (B.card : ℝ) * (1 / 6 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (X : ℝ) * (1 / 6 : ℝ) := by
          gcongr
          have hle : B.card ≤ (Finset.Icc 1 X).card := Finset.card_filter_le _ _
          simpa using (show (B.card : ℝ) ≤ ((Finset.Icc 1 X).card : ℝ) by exact_mod_cast hle)
      _ = (X : ℝ) / 6 := by ring
  linarith [sum_totient_div_ge X hX]

lemma inverted_ratio_closure {f : ℕ → ℝ} {F : ℕ → ℝ}
    (hf_nn : ∀ n : ℕ, 0 ≤ f n)
    (hf_big : ∀ X : ℕ, 12 ≤ X →
      (X : ℝ) / 12 ≤ (((Finset.Icc 1 X).filter (fun n => (X : ℝ) / 72 < f n)).card : ℝ))
    (hF_mono : Monotone F) (hF_pos : ∀ n : ℕ, 0 < F n)
    (hdec : HasDensityOneDecay (fun n => f n / F n)) :
    Tendsto (fun x : ℕ => F x / (x : ℝ)) atTop atTop ∧
    ¬ ClustersAtReal f (fun x => F (Nat.floor x)) := by
  have htend : Tendsto (fun x : ℕ => F x / (x : ℝ)) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro C
    set C' := max C 1
    have hC'_pos : 0 < C' := by positivity
    have hε_pos : 0 < 1 / (72 * C') := by positivity
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hdec (1 / (72 * C')) hε_pos) (1 / 12) (by norm_num)
    refine ⟨max 12 N, fun X hX => ?_⟩
    have hX12 : 12 ≤ X := le_trans (le_max_left _ _) hX
    have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
    have hbad := hN X (le_trans (le_max_right _ _) hX)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hbad
    set Good := (Finset.Icc 1 X).filter (fun n => (X : ℝ) / 72 < f n)
    set Bad := (Finset.Icc 1 X).filter (fun n => 1 / (72 * C') < |f n / F n|)
    have hbad_lt : (Bad.card : ℝ) < (X : ℝ) / 12 := by
      rw [div_lt_iff₀ hX_pos] at hbad; linarith
    have hne : (Good \ Bad).Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
      have : (Good.card : ℝ) ≤ (Bad.card : ℝ) := by exact_mod_cast Finset.card_le_card hemp
      linarith [hf_big X hX12]
    obtain ⟨n0, hn0⟩ := hne
    have hn0G := Finset.mem_filter.mp (Finset.mem_sdiff.mp hn0).1
    have hn0_notB := (Finset.mem_sdiff.mp hn0).2
    have hn0_le : n0 ≤ X := (Finset.mem_Icc.mp hn0G.1).2
    have hratio : f n0 / F n0 ≤ 1 / (72 * C') := by
      by_contra hgt
      push Not at hgt
      exact hn0_notB (Finset.mem_filter.mpr ⟨hn0G.1, by rwa [abs_of_nonneg (div_nonneg (hf_nn n0) (le_of_lt (hF_pos n0)))]⟩)
    have hFn0 : C' * (X : ℝ) < F n0 := by
      have h1 : f n0 ≤ F n0 / (72 * C') := by
        have := (div_le_iff₀ (hF_pos n0)).mp hratio
        rw [one_div_mul_eq_div] at this
        exact this
      have h2 := hn0G.2
      have h3 : (X : ℝ) / 72 < F n0 / (72 * C') := lt_of_lt_of_le h2 h1
      have hmul : (X : ℝ) / 72 * (72 * C') < F n0 :=
        (lt_div_iff₀ (by positivity : (0 : ℝ) < 72 * C')).mp h3
      have hlhs : (X : ℝ) / 72 * (72 * C') = C' * (X : ℝ) := by ring
      linarith
    have hFX : C' * (X : ℝ) ≤ F X := le_trans (le_of_lt hFn0) (hF_mono hn0_le)
    rw [le_div_iff₀ hX_pos]
    exact le_trans (mul_le_mul_of_nonneg_right (le_max_left C 1) (le_of_lt hX_pos)) hFX
  refine ⟨htend, ?_⟩
  intro hcl
  obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp htend 1
  obtain ⟨x, hx, h, hh, hh_pos, hge⟩ := hcl 4 (by norm_num) ((max 2 N : ℕ) : ℝ)
  set x0 := Nat.floor x
  have hx0_max : max 2 N ≤ x0 := Nat.le_floor hx
  have hx0N : N ≤ x0 := le_trans (le_max_right 2 N) hx0_max
  have hx02 : 2 ≤ x0 := le_trans (le_max_left 2 N) hx0_max
  have hx1 : (1 : ℝ) ≤ x := by
    have : (2 : ℝ) ≤ ((max 2 N : ℕ) : ℝ) := by exact_mod_cast le_max_left 2 N
    linarith
  have hFx0 : (x0 : ℝ) ≤ F x0 := by
    have := hN x0 hx0N
    have hx0_pos : (0 : ℝ) < (x0 : ℝ) := by exact_mod_cast (show 0 < x0 by omega)
    rwa [le_div_iff₀ hx0_pos, one_mul] at this
  have hx_lt : x < (x0 : ℝ) + 1 := Nat.lt_floor_add_one x
  have hcard : (((Finset.range (Nat.floor (x + h) + 1)).filter (fun n : ℕ =>
      x < (n : ℝ) + f n ∧ (n : ℝ) + f n < x + h)).card : ℝ) ≤ (x + h) + 1 := by
    have hle : ((Finset.range (Nat.floor (x + h) + 1)).filter (fun n : ℕ =>
        x < (n : ℝ) + f n ∧ (n : ℝ) + f n < x + h)).card ≤ Nat.floor (x + h) + 1 := by
      calc _ ≤ (Finset.range (Nat.floor (x + h) + 1)).card := Finset.card_filter_le _ _
        _ = Nat.floor (x + h) + 1 := Finset.card_range _
    have hfl : (Nat.floor (x + h) : ℝ) ≤ x + h := Nat.floor_le (by linarith)
    calc _ ≤ (Nat.floor (x + h) : ℝ) + 1 := by exact_mod_cast hle
      _ ≤ x + h + 1 := by linarith
  have h2_le_h : (2 : ℝ) ≤ h := le_trans (by exact_mod_cast hx02) (le_trans hFx0 hh)
  linarith

/-- Theorem 4(i): inverted-ratio closure for Euler's totient `φ`. -/
theorem erdos_122_inverted_totient {F : ℕ → ℝ} (hF_mono : Monotone F) (hF_pos : ∀ n, 0 < F n)
    (hdec : HasDensityOneDecay (fun n => (n.totient : ℝ) / F n)) :
    Tendsto (fun x : ℕ => F x / (x : ℝ)) atTop atTop ∧
    ¬ ClustersAtReal (fun n => (n.totient : ℝ)) (fun x => F (Nat.floor x)) := by
  refine inverted_ratio_closure (fun _ => by positivity) ?_ hF_mono hF_pos hdec
  intro X hX
  set A := (Finset.Icc 1 X).filter (fun n : ℕ => (n : ℝ) / 6 < (n.totient : ℝ))
  set B := (Finset.Icc 1 X).filter (fun n : ℕ => (X : ℝ) / 72 < (n.totient : ℝ))
  set S := Finset.Icc 1 (X / 12)
  have hsub : A ⊆ B ∪ S := by
    intro n hn
    have hf := Finset.mem_filter.mp hn
    by_cases hns : n ≤ X / 12
    · exact Finset.mem_union_right _ (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hf.1).1, hns⟩)
    · apply Finset.mem_union_left
      refine Finset.mem_filter.mpr ⟨hf.1, ?_⟩
      have hgt : X / 12 < n := by omega
      have hX_lt : (X : ℝ) / 12 < (n : ℝ) := by
        have h1 : X < 12 * n := by omega
        have h2 : (X : ℝ) < 12 * (n : ℝ) := by exact_mod_cast h1
        linarith
      linarith [hf.2]
  have hcard : (A.card : ℝ) ≤ (B.card : ℝ) + (S.card : ℝ) := by
    exact_mod_cast le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
  have hS : (S.card : ℝ) ≤ (X : ℝ) / 12 := by
    have : S.card = X / 12 := by simp [S]
    rw [this]
    have := Nat.div_mul_le_self X 12
    have h2 : ((X / 12 : ℕ) : ℝ) * 12 ≤ (X : ℝ) := by exact_mod_cast this
    linarith
  linarith [card_totient_gt_sixth X (by omega)]

/-- Theorem 4(ii): inverted-ratio closure for `σ = σ_1`. -/
theorem erdos_122_inverted_sigma {F : ℕ → ℝ} (hF_mono : Monotone F) (hF_pos : ∀ n, 0 < F n)
    (hdec : HasDensityOneDecay (fun n => (σ 1 n : ℝ) / F n)) :
    Tendsto (fun x : ℕ => F x / (x : ℝ)) atTop atTop ∧
    ¬ ClustersAtReal (fun n => (σ 1 n : ℝ)) (fun x => F (Nat.floor x)) := by
  refine inverted_ratio_closure (fun _ => by positivity) ?_ hF_mono hF_pos hdec
  intro X hX
  set B := (Finset.Icc 1 X).filter (fun n => (X : ℝ) / 72 < (σ 1 n : ℝ))
  have hsub : Finset.Icc (X / 2 + 1) X ⊆ B := by
    intro n hn
    have hmem := Finset.mem_Icc.mp hn
    have hn1 : 1 ≤ n := by omega
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn1, hmem.2⟩, ?_⟩
    have hsig : (n : ℝ) ≤ (σ 1 n : ℝ) := by
      rw [ArithmeticFunction.sigma_one_apply]
      have hd : n ∈ n.divisors := Nat.mem_divisors.mpr ⟨dvd_rfl, by omega⟩
      exact_mod_cast Finset.single_le_sum (fun d _ => Nat.zero_le d) hd
    have hgt : (X : ℝ) / 2 < (n : ℝ) := by
      have : X < 2 * n := by omega
      have : (X : ℝ) < 2 * (n : ℝ) := by exact_mod_cast this
      linarith
    linarith
  have hcard : ((Finset.Icc (X / 2 + 1) X).card : ℝ) ≤ (B.card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  have hc : (X : ℝ) / 12 ≤ ((Finset.Icc (X / 2 + 1) X).card : ℝ) := by
    have : (Finset.Icc (X / 2 + 1) X).card = X - X / 2 := by
      rw [Nat.card_Icc]; omega
    rw [this]
    have hnat : X ≤ 12 * (X - X / 2) := by omega
    have hr : (X : ℝ) ≤ 12 * ((X - X / 2 : ℕ) : ℝ) := by exact_mod_cast hnat
    linarith
  linarith

#print axioms master_window_bound
#print axioms erdos_122_totient
#print axioms erdos_122_sigma
#print axioms erdos_122_dedekindPsi
#print axioms erdos_122_sigma_k
#print axioms erdos_122_inverted_totient
#print axioms erdos_122_inverted_sigma

end Erdos122

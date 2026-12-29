module

public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Tactic

@[expose] public section

/-!
# Non-clustering in Erdős problem 122

The same increasing lower bound on the width works at every sufficiently
large starting point. The closed count uses positive indices. The two open
interval tests also allow index zero. For a real start the threshold uses
its integer part. The last two results treat the reverse ratio convention.
-/

open Filter BigOperators
open scoped ArithmeticFunction.sigma ArithmeticFunction.Moebius

namespace Erdos122

/-- A slowly growing integer scale from two square roots of half a binary logarithm. -/
def M (x : ℕ) : ℕ := max 2 (Nat.sqrt (Nat.sqrt (Nat.log 2 x / 2)))

/-- The base width at an integer start, with integer division. -/
def F0 (x : ℕ) : ℕ := x / M x

/-- The running maximum of the base widths up to and including the start. -/
def FUp (x : ℕ) : ℕ := (Finset.Iic x).sup F0

/-- For every positive tolerance the exceptional positive integers have natural density zero. -/
def HasDensityOneDecay (g : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    Tendsto (fun X : ℕ => (((Finset.Icc 1 X).filter (fun n => ε < |g n|)).card : ℝ) / (X : ℝ))
      atTop (nhds 0)

/-- The nonnegative function f has f(n)/n equal to the divisor sum of c(d)/d with |c(d)| ≤ K. -/
def HasBoundedDivisorRep (f : ℕ → ℝ) (c : ℕ → ℝ) (K : ℝ) : Prop :=
  0 ≤ K ∧ (∀ n : ℕ, 1 ≤ n → 0 ≤ f n) ∧
  (∀ d : ℕ, 1 ≤ d → |c d| ≤ K) ∧
  (∀ n : ℕ, 1 ≤ n → f n / (n : ℝ) = ∑ d ∈ n.divisors, c d / (d : ℝ))

/-- Number of positive indices for which n + f(n) belongs to the closed window from x to x + h. -/
noncomputable def countClosedPos (f : ℕ → ℝ) (x : ℕ) (h : ℝ) : ℕ :=
  ((Finset.Icc 1 (Nat.floor ((x : ℝ) + h))).filter (fun n : ℕ =>
    (x : ℝ) ≤ (n : ℝ) + f n ∧ (n : ℝ) + f n ≤ (x : ℝ) + h)).card

/-- Arbitrarily large integer starts admit open intervals of width at least F with unbounded count per unit width. -/
def ClustersAtNat (f : ℕ → ℝ) (F : ℕ → ℕ) : Prop :=
  ∀ C : ℝ, 0 < C → ∀ N : ℕ, ∃ x : ℕ, N ≤ x ∧ ∃ h : ℝ, (F x : ℝ) ≤ h ∧ 0 < h ∧
    C * h ≤ (((Finset.range (Nat.floor ((x : ℝ) + h) + 1)).filter (fun n : ℕ =>
      (x : ℝ) < (n : ℝ) + f n ∧ (n : ℝ) + f n < (x : ℝ) + h)).card : ℝ)

/-- The same clustering test for arbitrary real starting points and real thresholds. -/
def ClustersAtReal (f : ℕ → ℝ) (F : ℝ → ℝ) : Prop :=
  ∀ C : ℝ, 0 < C → ∀ N : ℝ, ∃ x : ℝ, N ≤ x ∧ ∃ h : ℝ, F x ≤ h ∧ 0 < h ∧
    C * h ≤ (((Finset.range (Nat.floor (x + h) + 1)).filter (fun n : ℕ =>
      x < (n : ℝ) + f n ∧ (n : ℝ) + f n < x + h)).card : ℝ)

/-- The sum of kth powers of divisors divided by n to the power k minus one. -/
noncomputable def normSigma (k n : ℕ) : ℝ := (σ k n : ℝ) / (n : ℝ) ^ (k - 1)

/-- Dedekind psi as n times the sum of reciprocals of squarefree divisors. -/
noncomputable def dedekindPsi (n : ℕ) : ℝ :=
  (n : ℝ) * ∑ d ∈ n.divisors.filter Squarefree, (1 : ℝ) / (d : ℝ)

end Erdos122

namespace Erdos122

/-- The uniform bound holds already at the base width, without the running maximum. -/
theorem master_window_bound {f c : ℕ → ℝ} {K : ℝ} (hrep : HasBoundedDivisorRep f c K)
    {x : ℕ} (hx : 48 ≤ x) {h : ℝ} (hh : (F0 x : ℝ) ≤ h) :
    (countClosedPos f x h : ℝ) ≤ (25 + 3 * K) * h := by
  sorry

end Erdos122

namespace Erdos122

/-- The running maximum diverges, is negligible relative to the totient on density one, and prevents clustering. -/
theorem erdos_122_totient :
    Monotone FUp ∧
    Tendsto FUp atTop atTop ∧
    HasDensityOneDecay (fun n => (FUp n : ℝ) / (n.totient : ℝ)) ∧
    (∀ x : ℕ, 48 ≤ x → ∀ h : ℝ, (FUp x : ℝ) ≤ h →
      (countClosedPos (fun n => (n.totient : ℝ)) x h : ℝ) ≤ 28 * h) ∧
    ¬ ClustersAtNat (fun n => (n.totient : ℝ)) FUp ∧
    ¬ ClustersAtReal (fun n => (n.totient : ℝ)) (fun x => (FUp (Nat.floor x) : ℝ)) := by
  sorry

end Erdos122

namespace Erdos122

/-- For the sum of divisors the decay holds pointwise, with the same window bound. -/
theorem erdos_122_sigma :
    Monotone FUp ∧
    Tendsto FUp atTop atTop ∧
    Tendsto (fun n : ℕ => (FUp n : ℝ) / (σ 1 n : ℝ)) atTop (nhds 0) ∧
    (∀ x : ℕ, 48 ≤ x → ∀ h : ℝ, (FUp x : ℝ) ≤ h →
      (countClosedPos (fun n => (σ 1 n : ℝ)) x h : ℝ) ≤ 28 * h) ∧
    ¬ ClustersAtNat (fun n => (σ 1 n : ℝ)) FUp ∧
    ¬ ClustersAtReal (fun n => (σ 1 n : ℝ)) (fun x => (FUp (Nat.floor x) : ℝ)) := by
  sorry

end Erdos122

namespace Erdos122

/-- The same threshold prevents clustering for Dedekind psi. -/
theorem erdos_122_dedekindPsi :
    Tendsto (fun n : ℕ => (FUp n : ℝ) / dedekindPsi n) atTop (nhds 0) ∧
    ¬ ClustersAtNat dedekindPsi FUp ∧
    ¬ ClustersAtReal dedekindPsi (fun x => (FUp (Nat.floor x) : ℝ)) := by
  sorry

end Erdos122

namespace Erdos122

/-- The normalized divisor power sums do not cluster for any positive integer exponent. -/
theorem erdos_122_sigma_k (k : ℕ) (hk : 1 ≤ k) :
    Tendsto (fun n : ℕ => (FUp n : ℝ) / normSigma k n) atTop (nhds 0) ∧
    ¬ ClustersAtNat (normSigma k) FUp ∧
    ¬ ClustersAtReal (normSigma k) (fun x => (FUp (Nat.floor x) : ℝ)) := by
  sorry

end Erdos122

namespace Erdos122

/-- If the totient is negligible relative to a positive monotone width on density one, that width grows faster than x. -/
theorem erdos_122_inverted_totient {F : ℕ → ℝ} (hF_mono : Monotone F) (hF_pos : ∀ n, 0 < F n)
    (hdec : HasDensityOneDecay (fun n => (n.totient : ℝ) / F n)) :
    Tendsto (fun x : ℕ => F x / (x : ℝ)) atTop atTop ∧
    ¬ ClustersAtReal (fun n => (n.totient : ℝ)) (fun x => F (Nat.floor x)) := by
  sorry

end Erdos122

namespace Erdos122

/-- The reverse ratio also forces superlinear growth and rules out clustering for the sum of divisors. -/
theorem erdos_122_inverted_sigma {F : ℕ → ℝ} (hF_mono : Monotone F) (hF_pos : ∀ n, 0 < F n)
    (hdec : HasDensityOneDecay (fun n => (σ 1 n : ℝ) / F n)) :
    Tendsto (fun x : ℕ => F x / (x : ℝ)) atTop atTop ∧
    ¬ ClustersAtReal (fun n => (σ 1 n : ℝ)) (fun x => F (Nat.floor x)) := by
  sorry

end Erdos122

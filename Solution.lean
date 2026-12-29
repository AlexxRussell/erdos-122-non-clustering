module

public import WindowProofs

@[expose] public section

open Filter BigOperators
open scoped ArithmeticFunction.sigma ArithmeticFunction.Moebius

namespace Erdos122

theorem master_window_bound {f c : ℕ → ℝ} {K : ℝ} (hrep : HasBoundedDivisorRep f c K)
    {x : ℕ} (hx : 48 ≤ x) {h : ℝ} (hh : (F0 x : ℝ) ≤ h) :
    (countClosedPos f x h : ℝ) ≤ (25 + 3 * K) * h := by
  exact Proof.master_window_bound hrep hx hh

end Erdos122

namespace Erdos122

theorem erdos_122_totient :
    Monotone FUp ∧
    Tendsto FUp atTop atTop ∧
    HasDensityOneDecay (fun n => (FUp n : ℝ) / (n.totient : ℝ)) ∧
    (∀ x : ℕ, 48 ≤ x → ∀ h : ℝ, (FUp x : ℝ) ≤ h →
      (countClosedPos (fun n => (n.totient : ℝ)) x h : ℝ) ≤ 28 * h) ∧
    ¬ ClustersAtNat (fun n => (n.totient : ℝ)) FUp ∧
    ¬ ClustersAtReal (fun n => (n.totient : ℝ)) (fun x => (FUp (Nat.floor x) : ℝ)) := by
  exact Proof.erdos_122_totient

end Erdos122

namespace Erdos122

theorem erdos_122_sigma :
    Monotone FUp ∧
    Tendsto FUp atTop atTop ∧
    Tendsto (fun n : ℕ => (FUp n : ℝ) / (σ 1 n : ℝ)) atTop (nhds 0) ∧
    (∀ x : ℕ, 48 ≤ x → ∀ h : ℝ, (FUp x : ℝ) ≤ h →
      (countClosedPos (fun n => (σ 1 n : ℝ)) x h : ℝ) ≤ 28 * h) ∧
    ¬ ClustersAtNat (fun n => (σ 1 n : ℝ)) FUp ∧
    ¬ ClustersAtReal (fun n => (σ 1 n : ℝ)) (fun x => (FUp (Nat.floor x) : ℝ)) := by
  exact Proof.erdos_122_sigma

end Erdos122

namespace Erdos122

theorem erdos_122_dedekindPsi :
    Tendsto (fun n : ℕ => (FUp n : ℝ) / dedekindPsi n) atTop (nhds 0) ∧
    ¬ ClustersAtNat dedekindPsi FUp ∧
    ¬ ClustersAtReal dedekindPsi (fun x => (FUp (Nat.floor x) : ℝ)) := by
  exact Proof.erdos_122_dedekindPsi

end Erdos122

namespace Erdos122

theorem erdos_122_sigma_k (k : ℕ) (hk : 1 ≤ k) :
    Tendsto (fun n : ℕ => (FUp n : ℝ) / normSigma k n) atTop (nhds 0) ∧
    ¬ ClustersAtNat (normSigma k) FUp ∧
    ¬ ClustersAtReal (normSigma k) (fun x => (FUp (Nat.floor x) : ℝ)) := by
  exact Proof.erdos_122_sigma_k k hk

end Erdos122

namespace Erdos122

theorem erdos_122_inverted_totient {F : ℕ → ℝ} (hF_mono : Monotone F) (hF_pos : ∀ n, 0 < F n)
    (hdec : HasDensityOneDecay (fun n => (n.totient : ℝ) / F n)) :
    Tendsto (fun x : ℕ => F x / (x : ℝ)) atTop atTop ∧
    ¬ ClustersAtReal (fun n => (n.totient : ℝ)) (fun x => F (Nat.floor x)) := by
  exact Proof.erdos_122_inverted_totient hF_mono hF_pos hdec

end Erdos122

namespace Erdos122

theorem erdos_122_inverted_sigma {F : ℕ → ℝ} (hF_mono : Monotone F) (hF_pos : ∀ n, 0 < F n)
    (hdec : HasDensityOneDecay (fun n => (σ 1 n : ℝ) / F n)) :
    Tendsto (fun x : ℕ => F x / (x : ℝ)) atTop atTop ∧
    ¬ ClustersAtReal (fun n => (σ 1 n : ℝ)) (fun x => F (Nat.floor x)) := by
  exact Proof.erdos_122_inverted_sigma hF_mono hF_pos hdec

end Erdos122

#print axioms Erdos122.master_window_bound
#print axioms Erdos122.erdos_122_totient
#print axioms Erdos122.erdos_122_sigma
#print axioms Erdos122.erdos_122_dedekindPsi
#print axioms Erdos122.erdos_122_sigma_k
#print axioms Erdos122.erdos_122_inverted_totient
#print axioms Erdos122.erdos_122_inverted_sigma

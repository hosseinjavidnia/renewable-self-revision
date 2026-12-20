import RenewableSelfRevision.JointLearning.Perturb
import RenewableSelfRevision.Learning.Weighted
import Mathlib.Analysis.Calculus.Deriv.Inv

noncomputable section
namespace RenewableSelfRevision.JointLearning
open Filter Topology Set Real Finset
open scoped Classical
open RenewableSelfRevision.Learning

variable {N M P Q : ℝ → ℝ} {ε δ G θ p : ℝ}

theorem derivative_ratio (hN : DifferentiableAt ℝ N θ)
    (hP : DifferentiableAt ℝ P θ) (hp : 0 < P θ) :
    deriv (fun x => N x/P x) θ * P θ = deriv N θ - N θ/P θ * deriv P θ := by
  rw [(hN.hasDerivAt.fun_div hP.hasDerivAt hp.ne').deriv]
  field_simp

theorem scalar_ratio {N P : ℝ} (h : N ∈ Icc 0 P) (hp : 0 < P) : |N/P| ≤ 1 := by
  rw [abs_div,abs_of_pos hp,abs_of_nonneg h.1,div_le_one hp]
  exact h.2

theorem ratio_size (hN : Scalar ε δ G θ N M) (hP : Scalar ε δ G θ P Q)
    (hM : M θ ∈ Icc 0 (Q θ)) (h : 0 < p) (hp : p ≤ Q θ) :
    |deriv (fun x => M x/Q x) θ| ≤ 2*G/p := by
  have hq := h.trans_le hp
  rw [le_div_iff₀ h]
  refine (mul_le_mul_of_nonneg_left hp (abs_nonneg _)).trans ?_
  rw [←abs_of_pos hq,←abs_mul,derivative_ratio hN.right hP.right hq,two_mul]
  refine (abs_sub _ _).trans (add_le_add hN.reference ?_)
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (scalar_ratio hM hq)).trans hP.reference

theorem conditional (hN : Scalar ε δ G θ N M) (hP : Scalar ε δ G θ P Q)
    (hn : N θ ∈ Icc 0 (P θ)) (hm : M θ ∈ Icc 0 (Q θ))
    (h : 0 < p) (hp : p ≤ Q θ) (he : ε < p/2) :
    p/2 < P θ ∧ |N θ/P θ - M θ/Q θ| ≤ 4*ε/p ∧
    |deriv (fun x => N x/P x) θ - deriv (fun x => M x/Q x) θ| ≤
      4*δ/p + 12*G*ε/p^2 := by
  have hq := h.trans_le hp
  have hL : p/2 < P θ := by linarith [(abs_le.mp hP.variation).1]
  have hP' : 0 < P θ := by linarith
  have hc : |N θ/P θ - M θ/Q θ| ≤ 4*ε/p :=
    (conditional_error ((abs_of_nonneg hm.1).trans_le hm.2) hN.variation hP.variation
      hL.le (half_pos h) hq).trans_eq (by ring)
  refine ⟨hL,hc,?_⟩
  let f := fun x => N x/P x
  let g := fun x => M x/Q x
  have hi : (deriv f θ - deriv g θ) * P θ = (deriv N θ - deriv M θ) -
      f θ * (deriv P θ - deriv Q θ) - (f θ - g θ) * deriv Q θ -
      deriv g θ * (P θ - Q θ) := by
    have hu := derivative_ratio hN.left hP.left hP'
    have hv := derivative_ratio hN.right hP.right hq
    unfold f g
    linarith
  have hz : |(deriv f θ - deriv g θ) * P θ| ≤ δ + δ + (4*ε/p)*G + (2*G/p)*ε := by
    rw [hi]
    refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans
      (add_le_add ((abs_sub _ _).trans (add_le_add hN.change ?_)) ?_)) ?_)
    · rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (scalar_ratio hn hP')).trans hP.change
    · rw [abs_mul]
      exact mul_le_mul hc hP.reference (abs_nonneg _) ((abs_nonneg _).trans hc)
    rw [abs_mul]
    have hg := ratio_size hN hP hm h hp
    exact mul_le_mul hg hP.variation (abs_nonneg _) ((abs_nonneg _).trans hg)
  rw [abs_mul,abs_of_pos hP'] at hz
  refine (le_of_mul_le_mul_right ?_ (half_pos h))
  exact ((mul_le_mul_of_nonneg_left hL.le (abs_nonneg _)).trans hz).trans_eq
    (by field_simp;ring)

theorem signed {x y z : ℝ} (h : |x-y| ≤ z) : |(2*x-1)-(2*y-1)| ≤ 2*z := by
  rw [sub_sub_sub_cancel_right,←mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact mul_le_mul_of_nonneg_left h (by norm_num)

end RenewableSelfRevision.JointLearning



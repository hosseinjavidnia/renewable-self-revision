import Mathlib.Analysis.Calculus.Gradient.Basic
import RenewableSelfRevision.Exchange.Margins
import RenewableSelfRevision.Commit.Loss

noncomputable section
namespace RenewableSelfRevision.Exchange
open Filter Topology Set Real Finset
open scoped Classical
open RenewableSelfRevision.Learning RenewableSelfRevision.Commit
open scoped RealInnerProductSpace

def target (R p : ℝ → ℝ) (e : Bool) (x : V) := R (x false) * chance e (p (x true))
def full (w v : Rows) (R p : ℝ → ℝ) (e : Bool) (x : V) :=
  gradient w (mean (target R p e x) v)

def protect (R : ℝ → ℝ) (x : V) := 2 * R (x false) - 1
def g₁ (R' y : ℝ) (e : Bool) (A : ℝ) := -R' * chance e y * A
def g₂ (R y' : ℝ) (e : Bool) (A : ℝ) := -R * sign e * y' * A

theorem affine_mean (w v : Rows) (S : ℝ) :
    gradient w (mean S v) = ∑ i,w i - S * volume w v := by
  rw [Learning.gradient,volume,mul_sum,← sum_sub_distrib,← sum_neg_distrib]
  exact sum_congr rfl fun i _ => by unfold mean; ring

variable {R p : ℝ → ℝ} {D d x y : ℝ}

theorem chance_derivative (hp : HasDerivAt p d y) (e : Bool) :
    HasDerivAt (fun z => chance e (p z)) (sign e * d) y := by
  cases e
  · simpa [chance,sign] using hp.const_sub (1:ℝ)
  · simpa [chance,sign] using hp

theorem full_gradient {x : V} (hR : HasDerivAt R D (x false))
    (hp : HasDerivAt p d (x true)) (w v : Rows) (e : Bool) :
    HasGradientAt (full w v R p e)
      (pair (g₁ D (p (x true)) e (volume w v)) (g₂ (R (x false)) d e (volume w v))) x := by
  let L : V →L[ℝ] ℝ := EuclideanSpace.proj false
  let M : V →L[ℝ] ℝ := EuclideanSpace.proj true
  have hr := hR.hasFDerivAt.comp x L.hasFDerivAt
  have hq := (chance_derivative hp e).hasFDerivAt.comp x M.hasFDerivAt
  have hz := ((hr.mul hq).mul_const (volume w v)).const_sub (∑ i, w i)
  rw [hasGradientAt_iff_hasFDerivAt]
  convert hz using 1
  · ext z; exact affine_mean w v _
  · ext z
    simp [euclid,L,M,g₁,g₂]
    ring

theorem protected_row {x : V} (hR : HasDerivAt R D (x false)) :
    HasFDerivAt (protect R) (sketch (2*D)) x := by
  let L : V →L[ℝ] ℝ := EuclideanSpace.proj false
  have hr := ((hR.const_mul 2).sub_const 1).hasFDerivAt.comp x L.hasFDerivAt
  convert hr using 1
  ext z; simp [sketch,L,mul_comm]

theorem protected_invariant (R : ℝ → ℝ) (x g : V) (α : ℝ) :
    protect R (x+P ((-α) • g)) = protect R x := by simp [protect]

theorem signs {S A : ℝ} (hS : 0 < S) (hD : 0 < D) (hd : 0 < d)
    (hy : y ∈ Ioo (0:ℝ) 1) (hA : 0 < A) (e : Bool) :
    g₁ D y e A < 0 ∧ sign e * g₂ S d e A < 0 := by
  have hc := (chance_mem hy e).1
  refine ⟨mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) hc) hA,?_⟩
  have ht := mul_pos (mul_pos hS hd) hA
  cases e <;> simp [g₂,sign] <;> linarith




theorem rising {f : ℝ → ℝ} (hf : HasDerivAt f d 0) (hd : 0 < d) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, f 0 < f t := by
  filter_upwards [hf.tendsto_slope_zero_right.eventually (lt_mem_nhds hd),
    self_mem_nhdsWithin] with t ht ht'
  change 0 < t at ht'
  change 0 < t⁻¹ • (f (0+t) - f 0) at ht
  rwa [zero_add,smul_eq_mul,mul_pos_iff_of_pos_left (inv_pos.mpr ht'),sub_pos] at ht

theorem small_step {x g : V} {e : Bool} (hr : 0 < R (x false))
    (hp : HasDerivAt p d (x true)) (hd : 0 < d) (hg : sign e * g true < 0) :
    ∀ᶠ α : ℝ in 𝓝[>] 0, target R p e x < target R p e (x+P ((-α) • g)) := by
  let f := fun t : ℝ => chance e (p (x true + t * (-g true)))
  have ht : HasDerivAt f ((sign e * d) * (-g true)) 0 := by
    have hu := ((hasDerivAt_id' (0:ℝ)).mul_const (-g true)).const_add (x true)
    have hv : HasDerivAt (fun z => chance e (p z)) (sign e * d)
        (x true+0*(-g true)) := by simpa using chance_derivative hp e
    simpa [f,Function.comp_def] using hv.comp (0:ℝ) hu
  have hh : 0 < sign e * d * (-g true) := by linarith [mul_neg_of_pos_of_neg hd hg]
  filter_upwards [rising ht hh] with α hα
  simpa [f,target] using mul_lt_mul_of_pos_left hα hr

theorem exact_improvement {x : V} {B r C W : ℕ} (e : Bool)
    (hb : B < r) (hc : C ≤ B) (hw : 4*r+B ≤ W)
    (hR : HasDerivAt R D (x false)) (hr : 0 < R (x false)) (hD : 0 < D)
    (hp : HasDerivAt p d (x true)) (hy : p (x true) ∈ Ioo (0:ℝ) 1) (hd : 0 < d)
    {w : Rows} (ha : ∀ i, 0 < w i) :
    let v := margins W (residual r B C e)
    ∃ g : V, HasGradientAt (full w v R p e) g x ∧ g false < 0 ∧ sign e * g true < 0 ∧
      (∀ α : ℝ, protect R (x+P ((-α) • g)) = protect R x) ∧
      ∀ᶠ α : ℝ in 𝓝[>] 0, target R p e x < target R p e (x+P ((-α) • g)) := by
  intro v
  have hs := (storage hb hc hw e).2.2.2.2.2.1
  have hv : 0 < volume w v := (volume_mem ha (show residual r B C e ≤ W by omega)).1
  obtain ⟨hl,hu⟩ := signs hr hD hd hy hv e
  exact ⟨_,full_gradient hR hp w v e,hl,hu,protected_invariant _ _ _,small_step hr hp hd hu⟩


end RenewableSelfRevision.Exchange

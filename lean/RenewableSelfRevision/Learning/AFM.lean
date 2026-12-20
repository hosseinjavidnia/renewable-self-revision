import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

open Set
open scoped RealInnerProductSpace

noncomputable section

namespace RenewableSelfRevision.Learning

def charge (e H s : ℝ) := e*s+H*s^2/2

theorem normalized_charge {e H s η : ℝ} (hH : 0 ≤ H) (hη : η ∈ Icc (0:ℝ) 1) :
    ∃ a : ℝ, η ≤ a ∧ IsGreatest
      {t ∈ Icc (0:ℝ) 1 | charge e H (t*s) ≤ η * charge e H s} a := by
  let A := {t ∈ Icc (0:ℝ) 1 | charge e H (t*s) ≤ η * charge e H s}
  have hh : η ∈ A := by
    refine ⟨hη,?_⟩
    unfold charge
    have hu := mul_nonneg (mul_nonneg hH (sq_nonneg s))
      (show 0 ≤ η-η^2 by nlinarith [hη.1,hη.2])
    linarith
  have hc : IsCompact A := by
    exact isCompact_Icc.inter_right (isClosed_le
      (show Continuous (fun t => charge e H (t*s)) by unfold charge; fun_prop) continuous_const)
  obtain ⟨a, ha⟩ := hc.exists_isGreatest ⟨η,hh⟩
  exact ⟨a, ha.2 hh, ha⟩

theorem charge_allowed {e H s a t b : ℝ} (he : 0 ≤ e) (hH : 0 ≤ H)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (ha : t ≤ a) (hc : charge e H (a*s) ≤ b) :
    charge e H (t*s) ≤ b := by
  refine le_trans ?_ hc
  unfold charge
  gcongr

theorem gain_ratio {D d κ t η α L A P : ℝ} (hA : 0 < A) (hP : 0 < P) (hα : 0 < α)
    (hL : α*L ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) (hη : η ≤ t)
    (hD : 0 < D) (hκ : κ = P/A)
    (hc : D ≤ α*A*(1+α*L/2)) (hp : α*P*t*(1-α*L*t/2) ≤ d) :
    t*κ*(1-α*L*t/2)/(1+α*L/2) ≤ d / D ∧
    t*κ/3 ≤ t*κ*(1-α*L*t/2)/(1+α*L/2) ∧ η*κ/3 ≤ t*κ/3 := by
  have hk : 0 < κ := hκ.symm ▸ div_pos hP hA
  have hu : α*L*t ≤ 1 := mul_le_one₀ hL.2 ht.1 ht.2
  have hn : 0 ≤ 1-α*L*t/2 := by linarith
  have hb : 0 < 1+α*L/2 := by linarith [hL.1]
  have htk := mul_nonneg ht.1 hk.le
  refine ⟨?_,?_,by gcongr⟩
  · have hi : t*κ*(1-α*L*t/2)/(1+α*L/2) = α*P*t*(1-α*L*t/2) / (α*A*(1+α*L/2)) := by
      rw [hκ]
      field_simp
    rw [hi]
    exact div_le_div₀ ((mul_nonneg (mul_nonneg (mul_pos hα hP).le ht.1) hn).trans hp) hp hD hc
  · rw [le_div_iff₀ hb, div_mul_eq_mul_div, div_le_iff₀ (by norm_num : (0:ℝ) < 3)]
    have hh := mul_le_mul_of_nonneg_left
      (show 1+α*L/2 ≤ (1-α*L*t/2)*3 by linarith [hL.2]) htk
    linarith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

structure Projector (A : E →L[ℝ] E) : Prop where
  fixed : ∀ x, A (A x) = A x
  adj : ∀ x y, ⟪A x,y⟫ = ⟪x,A y⟫

theorem Projector.energy {A : E →L[ℝ] E} (hA : Projector A) (x : E) :
    ⟪x,A x⟫ = ‖A x‖^2 := by
  rw [← real_inner_self_eq_norm_sq, hA.adj, hA.fixed]

theorem Projector.contract {A : E →L[ℝ] E} (hA : Projector A) (x : E) :
    ‖A x‖ ≤ ‖x‖ := by
  have hh := real_inner_le_norm x (A x)
  rw [hA.energy] at hh
  nlinarith [norm_nonneg x, norm_nonneg (A x)]

def lossControl (f : E → ℝ) (x g : E) (L : ℝ) (d : E) :=
  |f (x+d) - f x - ⟪g,d⟫| ≤ L*‖d‖^2/2

theorem projected_control {f : E → ℝ} {x g : E} {L α t : ℝ}
    {A : E →L[ℝ] E} (hA : Projector A) (hα : 0 < α) (ht : 0 ≤ t)
    (h : lossControl f x g L (t • ((-α) • A g))) :
    f x - f (x+t • ((-α) • A g)) ∈
      Icc (α*‖A g‖^2*t*(1-α*L*t/2)) (α*‖A g‖^2*t*(1+α*L*t/2)) := by
  unfold lossControl at h
  rw [real_inner_smul_right, real_inner_smul_right, hA.energy, norm_smul, norm_smul,
     Real.norm_eq_abs, Real.norm_eq_abs, abs_neg, abs_of_nonneg ht, abs_of_pos hα, abs_le] at h
  constructor <;> linarith [h.1,h.2]


def fraction (A P : E →L[ℝ] E) (g : E) := ‖P g‖ ^ 2 / ‖A g‖ ^ 2

theorem projector_fraction {A P : E →L[ℝ] E} (hP : Projector P) (hPA : ∀ x, P (A x) = P x)
    {g : E} (hp : P g ≠ 0) : 0 < ‖A g‖^2 ∧ fraction A P g ∈ Ioc (0:ℝ) 1 := by
  have hh := hP.contract (A g)
  rw [hPA] at hh
  have hpos := norm_pos_iff.mpr hp
  have hq : 0 < ‖A g‖^2 := sq_pos_of_pos (lt_of_lt_of_le hpos hh)
  exact ⟨hq, div_pos (sq_pos_of_pos hpos) hq, (div_le_one hq).mpr (by gcongr)⟩

/-- Two-sided loss certificates are required only at the two paid endpoints.
The lower side at the comparator gives the upper bound on the denominator. -/
theorem persistent_gain {A P : E →L[ℝ] E} (hA : Projector A) (hP : Projector P)
    (hPA : ∀ x, P (A x) = P x) {f : E → ℝ} {x g : E} {L α t η : ℝ}
    (hα : 0 < α) (hL : α*L ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) (hη : η ≤ t)
    (hD : 0 < f x - f (x+(-α) • A g)) (hp : P g ≠ 0)
    (hc : lossControl f x g L ((-α) • A g))
    (hv : lossControl f x g L (t • P ((-α) • A g))) :
    let κ := fraction A P g
    let d := f x - f (x + t • P ((-α) • A g))
    let D := f x - f (x + (-α) • A g)
    t*κ*(1-α*L*t/2)/(1+α*L/2) ≤ d / D ∧
    t*κ/3 ≤ t*κ*(1-α*L*t/2)/(1+α*L/2) ∧ η*κ/3 ≤ t*κ/3 := by
  dsimp only
  rw [map_smul, hPA] at hv ⊢
  have hh := (projector_fraction hP hPA hp).1
  refine gain_ratio hh (sq_pos_of_pos (norm_pos_iff.mpr hp)) hα hL ht hη hD rfl ?_
    (projected_control hP hα ht.1 hv).1
  simpa only [one_smul, mul_one] using (projected_control (A := A) (x := x) (g := g)
    (L := L) (f := f) hA hα (show 0 ≤ (1:ℝ) by norm_num) (by rwa [one_smul])).2

theorem affine_gain {A P : E →L[ℝ] E} (hA : Projector A) (hP : Projector P)
    (hPA : ∀ x, P (A x) = P x) {f : E → ℝ} {x g : E} {α t : ℝ} (hα : 0 < α)
    (hp : P g ≠ 0)
    (hc : lossControl f x g 0 ((-α) • A g))
    (hv : lossControl f x g 0 (t • P ((-α) • A g))) :
    (f x - f (x + t • P ((-α) • A g))) / (f x - f (x + (-α) • A g)) =
      t * fraction A P g := by
  rw [map_smul, hPA] at hv ⊢
  have hh := (projector_fraction hP hPA hp).1
  simp only [lossControl, zero_mul, zero_div, abs_nonpos_iff, real_inner_smul_right,
    hA.energy, hP.energy] at hc hv
  rw [show f x - f (x + t • (-α) • P g) = t*α*‖P g‖^2 by linarith,
      show f x - f (x + (-α) • A g) = α*‖A g‖^2 by linarith, fraction]
  field_simp

end RenewableSelfRevision.Learning


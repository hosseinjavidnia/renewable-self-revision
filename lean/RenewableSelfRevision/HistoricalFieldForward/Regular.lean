import RenewableSelfRevision.HistoricalFieldForward.Uniqueness

/-! Compact positive-time window. Extend by clamping time at its endpoints
before testing regularity. Only spatial derivatives enter R. -/
noncomputable section
namespace RenewableSelfRevision.HistoricalFieldForward
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped ENNReal
open HistoricalFieldClosure

namespace PDE
open Wave
variable {ι : Type*} [Fintype ι]


variable {q R : ℝ → (ι → ℝ) → ℝ} {a b : ℝ}

structure Regular (q R : ℝ → (ι → ℝ) → ℝ) : Prop where
  density : ∀ t, Continuous (q t)
  integrable : ∀ t, Integrable (q t)
  cont : Continuous (Function.uncurry R)
  bound : ∃ K : ℝ, ∀ t y, |R t y| ≤ K
  envelope : ∃ g : (ι → ℝ) → ℝ, Integrable g ∧ ∀ t y, |R t y| ≤ g y

def increment (R : ℝ → (ι → ℝ) → ℝ) (a t : ℝ) (y : ι → ℝ) := ∫ s in Ioc a t, R s y

variable (h : Regular q R)
include h
theorem Regular.time (ξ : ι → ℝ) : Continuous (fun t => FT (R t) ξ) := by
  obtain ⟨g,hg,hb⟩ := h.envelope
  have hc t : Continuous (R t) :=
    h.cont.comp (continuous_const.prodMk continuous_id)
  refine continuous_of_dominated (bound:=g) (fun t => ((hc t).smul (nice ξ)).aestronglyMeasurable)
    (fun t => Eventually.of_forall fun y => ?_) hg (Eventually.of_forall fun y => ?_)
  · simpa only [norm_smul,modulus,mul_one,Real.norm_eq_abs] using hb t y
  exact (h.cont.comp (continuous_id.prodMk continuous_const)).smul continuous_const

theorem Regular.integral (a t : ℝ) :
    Integrable (Function.uncurry R) ((volume.restrict (Ioc a t)).prod volume) := by
  obtain ⟨g,hg,hb⟩ := h.envelope
  exact (hg.comp_snd _).mono' h.cont.aestronglyMeasurable
    (Eventually.of_forall fun y => hb y.1 y.2)

theorem Regular.spatial (a t : ℝ) : Continuous (increment R a t) := by
  obtain ⟨K,hK⟩ := h.bound
  have hc y : Continuous (fun s => R s y) :=
    h.cont.comp (continuous_id.prodMk continuous_const)
  refine continuous_of_dominated (bound:=fun _ => K)
    (fun y => (hc y).aestronglyMeasurable) (fun y => Eventually.of_forall fun t => hK t y)
    (integrable_const _) (Eventually.of_forall fun t => ?_)
  exact h.cont.comp (continuous_const.prodMk continuous_id)

theorem Regular.swap (a t : ℝ) (ξ : ι → ℝ) :
    FT (increment R a t) ξ = ∫ s in Ioc a t, FT (R s) ξ := by
  have hi : Integrable (Function.uncurry (fun s y => R s y • W ξ y))
      ((volume.restrict (Ioc a t)).prod volume) := by
    refine (h.integral a t).mono
      (h.cont.smul ((nice ξ).comp continuous_snd)).aestronglyMeasurable ?_
    exact Eventually.of_forall fun y => by simp [Function.uncurry,modulus]
  unfold FT increment
  rw [integral_integral_swap hi]
  simp only [integral_smul_const]

end PDE

end RenewableSelfRevision.HistoricalFieldForward

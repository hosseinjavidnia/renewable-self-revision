import RenewableSelfRevision.HistoricalFieldForward.Shift
noncomputable section
namespace RenewableSelfRevision.HistoricalFieldForward
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped ENNReal
open HistoricalFieldClosure

namespace PDE
open Wave
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

structure Partial (i : ι) (f g : (ι → ℝ) → ℝ) : Prop where
  cont : Continuous f
  integrable : Integrable f
  diff : ∀ y s, HasDerivAt (fun u => f (shift i u y)) (g (shift i s y)) s
  cont' : Continuous g
  envelope : ∃ h : (ι → ℝ) → ℝ, Integrable h ∧
    ∀ y, ∀ s ∈ Metric.ball (0:ℝ) 1, |g (shift i s y)| ≤ h y

theorem derivative {i : ι} {f g : (ι → ℝ) → ℝ} (h : Partial i f g) (ξ : ι → ℝ) :
    FT g ξ = FT f ξ * (-(ξ i:ℂ)*Complex.I) := by
  let F (f : (ι → ℝ) → ℝ) (s : ℝ) (y : ι → ℝ) := f (shift i s y) • W ξ y
  have hc {u : (ι → ℝ) → ℝ} (hu : Continuous u) (s : ℝ) : Continuous (F u s) :=
    (hu.comp (continuous_id.add continuous_const)).smul (nice ξ)
  have he (u) : F u 0 = fun y => u y • W ξ y := by funext y;simp [F,shift]
  have hi : Integrable (F f 0) := (he f).symm ▸ finite h.integrable ξ
  obtain ⟨H,hH,hb⟩ := h.envelope
  have hh : HasDerivAt (fun s => ∫ y, F f s y) (∫ y, F g 0 y) 0 :=
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=F f) (F':=F g)
      (by norm_num : (0:ℝ) < 1)
      (Eventually.of_forall fun s => (hc h.cont s).aestronglyMeasurable) hi
      (hc h.cont' 0).aestronglyMeasurable
      (Eventually.of_forall fun y s hs => by simpa [F,modulus] using hb y s hs)
      hH (Eventually.of_forall fun y s _ => (h.diff y s).smul_const _)).2
  rw [he g] at hh
  exact hh.unique (((shift_derivative (ξ i)).const_mul (FT f ξ)).congr_of_eventuallyEq
    (Eventually.of_forall fun s => shift_integral i s ξ f))

theorem second {i : ι} {f g k : (ι → ℝ) → ℝ}
    (h : Partial i f g) (h' : Partial i g k) (ξ : ι → ℝ) :
    FT k ξ = FT f ξ * (-(ξ i:ℂ)^2) := by
  rw [derivative h' ξ,derivative h ξ,mul_assoc]
  congr 1
  linear_combination (ξ i:ℂ)^2 * Complex.I_sq

end PDE

end RenewableSelfRevision.HistoricalFieldForward

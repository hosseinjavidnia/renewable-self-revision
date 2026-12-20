import RenewableSelfRevision.Boundary.Pair
import RenewableSelfRevision.Boundary.Kernel

/-! No optimization over couplings is needed for measurable prefix spaces.
A single explicit coupling at each admissible pair suffices. -/
noncomputable section
namespace RenewableSelfRevision.Boundary
open MeasureTheory ProbabilityTheory

variable {X Y A H : Type*} [MeasurableSpace X] [MeasurableSpace Y]

theorem paired_integral {μ : Measure X} {ν : Measure Y} {γ : Measure (X × Y)}
    {u : X → ℝ} {v : Y → ℝ} {B : X × Y → ℝ}
    (hμ : γ.map Prod.fst = μ) (hν : γ.map Prod.snd = ν) (hu : Integrable u μ)
    (hv : Integrable v ν) (hb : Integrable B γ)
    (h : ∀ x y, (u x + v y)/2 ≤ B (x,y)) :
    ((∫ x, u x ∂μ) + ∫ y, v y ∂ν)/2 ≤ ∫ p, B p ∂γ := by
  subst μ ν
  have ha := hu.comp_measurable measurable_fst
  have hc := hv.comp_measurable measurable_snd
  change Integrable (fun p : X × Y => u p.1) γ at ha
  change Integrable (fun p : X × Y => v p.2) γ at hc
  rw [integral_map measurable_fst.aemeasurable hu.aestronglyMeasurable,
    integral_map measurable_snd.aemeasurable hv.aestronglyMeasurable,
    ←integral_add ha hc,←integral_div]
  exact integral_mono ((ha.add hc).div_const _) hb fun p => h p.1 p.2

structure Observed (A H X : Type*) [MeasurableSpace X] where
  read : X → H
  step : A → Kernel X X
  terminal : X → ℝ

namespace Observed
def play (P : Observed A H X) (π : ℕ → H → A) : ℕ → X → ℝ
  | 0, x => P.terminal x
  | n+1, x => ∫ y, play P π n y ∂P.step (π n (P.read x)) x

theorem certificate (P : Observed A H X) (Q : Observed A H Y)
    {M : H → Menu A} {π : ℕ → H → A} (hπ : Causal M π)
    (B : ℕ → X × Y → ℝ)
    (hp : ∀ n x a, Integrable (P.play π n) (P.step a x))
    (hq : ∀ n y b, Integrable (Q.play π n) (Q.step b y))
    (hz : ∀ x y, (P.terminal x + Q.terminal y)/2 ≤ B 0 (x,y))
    (hs : ∀ n x y ab, ab ∈ (actions M (P.read x) (Q.read y)).allowed →
      ∃ γ : Measure (X × Y), γ.map Prod.fst = P.step ab.1 x ∧ γ.map Prod.snd = Q.step ab.2 y ∧
        Integrable (B n) γ ∧ (∫ p, B n p ∂γ) ≤ B (n+1) (x,y))
    (n : ℕ) (x : X) (y : Y) :
    (P.play π n x + Q.play π n y)/2 ≤ B n (x,y) := by
  induction n generalizing x y with
  | zero => exact hz x y
  | succ n ih =>
    obtain ⟨γ,hx,hy,hb,hle⟩ := hs n x y _ (hπ.common n _ _)
    exact (paired_integral hx hy (hp n _ _) (hq n _ _) hb ih).trans hle

end Observed

theorem independent_seed {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {V : Ω → ℝ} (hi : Integrable V μ) {c : ℝ}
    (hv : ∀ᵐ ω ∂μ, V ω ≤ c) : (∫ ω, V ω ∂μ) ≤ c := by
  simpa using integral_mono_ae hi (integrable_const c) hv

end RenewableSelfRevision.Boundary

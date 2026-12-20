import Mathlib.Probability.Independence.InfinitePi
import RenewableSelfRevision.TenureAudit.Suspension

noncomputable section
namespace RenewableSelfRevision.Tenure.Snapshot
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped Classical
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {F : Ω × ℝ → ℝ} {D : Ω → ℝ} {θ : Ω → Ω} {t : ℝ}

theorem iid_shift (μ : Measure Ω) [IsProbabilityMeasure μ] :
    MeasurePreserving (fun w : ℕ → Ω => fun i => w (i+1))
      (Measure.infinitePi (fun _ : ℕ => μ)) (Measure.infinitePi (fun _ : ℕ => μ)) := by
  let m := Measure.infinitePi (fun _ : ℕ => μ)
  let Y (i : ℕ) (w : ℕ → Ω) := w i
  have ht : iIndepFun Y m :=
    iIndepFun_infinitePi (μ:=fun _ : ℕ => μ) (X:=fun _ => id) (fun _ => measurable_id)
  have he (i : ℕ) : m.map (Y (i+1)) = μ :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ => μ) (i+1)).map_eq
  refine ⟨measurable_pi_lambda _ (fun i => measurable_pi_apply _),?_⟩
  have h := (iIndepFun_iff_map_fun_eq_infinitePi_map
    (X:=fun i => Y (i+1)) (fun _ => measurable_pi_apply _)).mp (ht.precomp Nat.succ_injective)
  simp only [he] at h
  exact h

theorem site_mean [IsProbabilityMeasure μ] (hd : Measurable D) (hn : ∀ ω, 0 ≤ D ω)
    (hi : Integrable D μ) (hθ : MeasurePreserving θ μ μ)
    (hf : Measurable F) (h : ∀ p, ‖F p‖ ≤ 1) (ht : 0 ≤ t)
    (hs : ∀ᵐ ω ∂μ, ∀ s, 0 ≤ s → F (ω,D ω+s) = F (θ ω,s))
    {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]
    (P : Site S A) {f g : A → S → ℝ} {a : ℝ}
    (hu : P.Bill μ f (sectionTime F D 0) 0) (hv : P.Bill μ g D a) :
    view μ D F t = P.earned f / (a + P.earned g) := by
  rw [stationary hd hn hi hθ hf h ht hs,duration,
    hu.mean P (section_integrable hf h hd hn hi 0),hv.mean P hi,zero_add]

end RenewableSelfRevision.Tenure.Snapshot

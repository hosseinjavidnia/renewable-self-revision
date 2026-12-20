import RenewableSelfRevision.Admission.Evidence
import RenewableSelfRevision.Learning.Precision
import Mathlib.MeasureTheory.Measure.Prod
open MeasureTheory ProbabilityTheory Set Real RenewableSelfRevision.Learning
open scoped ENNReal

noncomputable section

namespace RenewableSelfRevision.Admission

variable {Ω : Type*} {m : MeasurableSpace Ω}
  {μ : Measure Ω} {F : Filtration ℕ m}
  {ι : Type*} [Fintype ι]

open Filter

def Covered (T : ι → Trials μ F) (η : ℝ) (ω : Ω) : Prop :=
  ∀ i k, 0 < retained (T i) k ω → ∀ d β, valid (T i) k ω d β →
    |average (T i) k ω - d| ≤ width (T i) k ω β (Fintype.card ι) η

theorem protect [Nonempty ι] [IsProbabilityMeasure μ] (T : ι → Trials μ F)
    {η : ℝ} (hη : 0 < η) (h1 : η ≤ 1) {C : Set Ω} {ε : ℝ} (hC : μ.real Cᶜ ≤ ε) :
    μ.real {ω | ω ∉ C ∨ ¬ Covered T η ω} ≤ η+ε ∧
    1-η-ε ≤ μ.real {ω | ω ∈ C ∧ Covered T η ω} := by
  let E := {ω | ω ∉ C ∨ ¬ Covered T η ω}
  let A := {ω | ω ∈ C ∧ Covered T η ω}
  have he : E ⊆ Bad T η ∪ Cᶜ := by
    intro ω h
    rcases h with c|c
    · exact Or.inr c
    · left
      by_contra hb
      exact c (fun i k hn _ _ hv => enclosure T hb i k hn hv)
  have he' := (measureReal_mono he).trans ((measureReal_union_le _ _).trans
    (add_le_add (simultaneous T hη h1) hC))
  have hall : univ ⊆ E ∪ A := by
    intro ω _
    by_cases h : ω ∈ C ∧ Covered T η ω
    · exact Or.inr h
    left
    exact or_iff_not_imp_left.mpr fun hc hs => h ⟨not_not.mp hc, hs⟩
  have ha := (measureReal_mono (μ := μ) hall).trans (measureReal_union_le _ _)
  simp only [measureReal_def, measure_univ, ENNReal.toReal_one] at ha
  change 1 ≤ μ.real E + μ.real A at ha
  exact ⟨he', show 1 - η - ε ≤ μ.real A by linarith⟩

theorem separation {η d b : ℝ} (hη : 0 < η) (h1 : η ≤ 1) {R : ℕ} (hR : 0 < R)
    (hd : 2*b < d) :
    ∀ᶠ n : ℕ in atTop, 2 * (a R η n + b) < d := by
  have hc : 1 ≤ (R:ℝ) := by exact_mod_cast hR
  have hp : (0:ℝ) < R := by positivity
  have h := radius_tends (div_pos hη hp) ((div_le_one hp).mpr (h1.trans hc))
  filter_upwards [h.eventually (gt_mem_nhds (show (0:ℝ) < d/2-b by linarith))] with n hn
  rw [a_eq]
  change radius (η/R) ↑n < d/2-b at hn
  linarith

theorem paired_bound {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
    |x-y| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]

theorem full_range (T : Trials μ F) {k : ℕ} {ω : Ω} (hn : 0 < retained T k ω)
    (R : ℕ) (η : ℝ) :
    average T k ω - width T k ω (fun _ => 2) R η ≤ 0 := by
  have h : rawScore T k ω ≤ retained T k ω := by
    apply Finset.sum_le_sum
    intro i _
    rcases T.keep_cases i ω with hx|hx
    · simp [hx]
    · simpa only [hx, one_mul] using (le_abs_self _).trans (T.mark_bound i ω)
  have hc : cost T k ω (fun _ => 2) = retained T k ω * 2 :=
    (Finset.sum_mul ..).symm
  have ha : average T k ω ≤ 1 := (div_le_one hn).mpr h
  rw [width, hc, mul_div_cancel_left₀ _ hn.ne']
  linarith [show 0 ≤ a R η (retained T k ω) from sqrt_nonneg _]

theorem indistinguishable {X S : Type*} [MeasurableSpace X] [MeasurableSpace S]
    (m₁ m₂ : Measure X) (s : Measure S) (f : X × S → Bool)
    (h : m₁ = m₂) {α : ℝ}
    (hα : (m₂.prod s).real {x | f x = true} ≤ α) :
    (m₁.prod s).real {x | f x = true} = (m₂.prod s).real {x | f x = true} ∧
    (m₁.prod s).real {x | f x = true} ≤ α := by
  subst m₂
  exact ⟨rfl,hα⟩

end RenewableSelfRevision.Admission

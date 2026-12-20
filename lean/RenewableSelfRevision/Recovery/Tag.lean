import RenewableSelfRevision.Recovery.Bill
import RenewableSelfRevision.Formation.Exposure
noncomputable section
namespace RenewableSelfRevision.Recovery
open Filter Set Topology Real RenewableSelfRevision.Learning RenewableSelfRevision.Formation
open scoped RealInnerProductSpace Classical

variable {i : Plant} {C p ε : ℝ}

open MeasureTheory ProbabilityTheory RenewableSelfRevision.Response RenewableSelfRevision.Response.Assay
variable {Ω : Type*} {m : MeasurableSpace Ω}
    {μ : Measure Ω} {F : Filtration ℕ m}
    {α τ : ℝ} {n : ℕ}

namespace Tag
variable [IsProbabilityMeasure μ]

theorem cases {truth obs err jump miss : Set Ω}
    (h : ∀ ω ∉ err ∪ jump ∪ miss, ω ∈ truth ↔ ω ∈ obs) :
    |μ.real obs - μ.real truth| ≤ μ.real err+μ.real jump+μ.real miss := by
  let B := err ∪ jump ∪ miss
  have he : μ.real B ≤ μ.real err+μ.real jump+μ.real miss :=
    (measureReal_union_le ..).trans (add_le_add_right (measureReal_union_le ..) _)
  have hh : obs ⊆ truth ∪ B := by
    intro ω hw;exact or_iff_not_imp_right.mpr fun hn => (h _ hn).mpr hw
  have ht : truth ⊆ obs ∪ B := by
    intro ω hw;exact or_iff_not_imp_right.mpr fun hn => (h _ hn).mp hw
  exact abs_le.mpr ⟨by linarith [measureReal_mono (μ:=μ) ht,measureReal_union_le (μ:=μ) obs B],
    by linarith [measureReal_mono (μ:=μ) hh,measureReal_union_le (μ:=μ) truth B]⟩

omit [IsProbabilityMeasure μ] in
theorem serial {A B I : Type*} [Fintype A] [Fintype B] [Fintype I]
    (mark : A → B → I → ℝ) (P : A → ℝ) (Q : B → ℝ) (R : I → ℝ) :
    (∑ x, P x * ∑ y, Q y * ∑ t, R t * mark x y t) =
    ∑ y, Q y * ∑ t, R t * ∑ x, P x * mark x y t := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun x _ => by ring

theorem old_duty {old table : Set Ω} (h : IndepSet old table μ) (ha : MeasurableSet old) (hb : MeasurableSet table)
    (d t z : ℝ) (he : μ.real old = exp (-(d*t))) (ht : z ≤ μ.real table) :
    exp (-(d*t)) * z ≤ μ.real (old ∩ table) := by
  have hh := (indepSet_iff_measure_inter_eq_mul ha hb μ).mp h
  have hg : μ.real (old ∩ table) = μ.real old*μ.real table := by simp [Measure.real,hh]
  rw [hg,he]
  exact mul_le_mul_of_nonneg_left ht (exp_pos _).le

theorem commissioned (pending : ℕ → Set Ω) (D : ℕ → Set Ω)
    (a : ℕ) (ready init support : Set Ω) {η z : ℝ}
    (hf : ∀ i, μ.real (pending i ∩ D i) = μ.real (pending i)/2)
    (hm : ∀ i, MeasurableSet (D i))
    (hr : ∀ i, pending (i+1) ⊆ pending i)
    (hc : ∀ i, μ.real (pending (i+1) ∩ D i) ≤ 0.01 * μ.real (pending i ∩ D i))
    (hk : univ ⊆ ready ∪ (support ∪ (pending a ∪ init)))
    (hs : μ.real support ≤ z) (hi : μ.real init ≤ η/4) :
    1 - z - 0.51^a - η/4 ≤ μ.real ready := by
  refine Formation.commissioning pending (fun i => μ.real (pending i ∩ D i)) a ready init support
    hf (fun i => ?_) hk hs hi
  have hd : pending (i+1) ⊆ (pending i \ D i) ∪ (pending (i+1) ∩ D i) := by
    intro ω hw
    by_cases h : ω ∈ D i
    · exact Or.inr ⟨hw,h⟩
    exact Or.inl ⟨hr i hw,h⟩
  have hh := (measureReal_mono (μ:=μ) hd).trans (measureReal_union_le ..)
  have hr₁ := measureReal_diff_add_inter (μ:=μ) (s:=pending i) (hm i)
  linarith [hc i, hf i, measureReal_nonneg (μ:=μ) (s:=pending i)]

end Tag
end RenewableSelfRevision.Recovery

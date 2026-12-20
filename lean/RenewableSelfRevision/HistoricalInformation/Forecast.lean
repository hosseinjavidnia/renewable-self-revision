import RenewableSelfRevision.HistoricalInformation.Probe
import RenewableSelfRevision.Predictor.Value

noncomputable section
namespace RenewableSelfRevision.HistoricalInformation
open Real MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal Classical ProbabilityTheory

variable {X Y A : Type*} [MeasurableSpace X] {μ ν ρ : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]
    {H : ℕ} {S : Set X} {r : ℝ}

theorem finite_tail (T : X → ℕ) (h : Measurable T) (H : ℕ) :
    (∫ x, ((min (T x) H):ℝ) ∂μ) = ∑ n ∈ Finset.range H,μ.real {x | n < T x} := by
  let B := fun n => {x | n < T x}
  have hm (n) : MeasurableSet (B n) := measurableSet_lt measurable_const h
  have he (x : X) : ((min (T x) H):ℝ) =
      ∑ n ∈ Finset.range H, (B n).indicator (fun _ => (1:ℝ)) x := by
    have hh : (Finset.range H).filter (fun n => x ∈ B n) = Finset.range (min (T x) H) := by
      ext n;simp [B,and_comm]
    symm
    trans ∑ _n ∈ (Finset.range H).filter (fun n => x ∈ B n), (1:ℝ)
    · rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro n _;by_cases hx : x ∈ B n <;>simp [hx]
    rw [hh,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one]
    simp
  simp_rw [he]
  rw [integral_finset_sum _ (fun n _ => (integrable_const _).indicator (hm n))]
  simp only [integral_indicator (hm _),setIntegral_const,smul_eq_mul,mul_one,B]

theorem tail_anti (T : X → ℕ) (n : ℕ) :
    μ.real {x | n+1 < T x} ≤ μ.real {x | n < T x} :=
  measureReal_mono (fun _ hx => lt_trans (Nat.lt_succ_self n) hx)

omit [IsProbabilityMeasure μ] in
theorem free_information [Nonempty A] {f : A → X → ℝ} {g : X → ℝ} {p : A → ℝ}
    (hi : ∀ a,Integrable (f a) μ) (hc : ∀ a,p a = ∫ x,f a x ∂μ)
    (hg : Integrable g μ) (hh : ∀ a,∀ᵐ x ∂μ, f a x ≤ g x) :
    (⨆ a,p a) ≤ ∫ x,g x ∂μ :=
  ciSup_le fun a => (hc a).le.trans (integral_mono_ae (hi a) hg (hh a))

theorem ordering [Nonempty A] (f g : A → ℕ → ℝ) (hf : ∀ a i,i < H → f a i ≤ g a i)
    (hg : ∀ a i,i < H → g a i ≤ 1) :
    (⨆ a,∑ i ∈ Finset.range H,f a i) ≤ ⨆ a,∑ i ∈ Finset.range H,g a i := by
  have hb : BddAbove (range (fun a => ∑ i ∈ Finset.range H,g a i)) :=
    ⟨∑ _i ∈ Finset.range H,(1:ℝ),forall_mem_range.mpr fun a => Finset.sum_le_sum
      (fun i hi => hg a i (Finset.mem_range.mp hi))⟩
  exact ciSup_le fun a => (Finset.sum_le_sum
    (fun i hi => hf a i (Finset.mem_range.mp hi))).trans (le_ciSup hb a)

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem tv_le (h : ∀ s,MeasurableSet s → μ.real s - ν.real s ≤ r) :
    tv μ ν ≤ r := by
  refine csSup_le ⟨_,∅,MeasurableSet.empty,rfl⟩ ?_
  rintro _ ⟨s,hs,rfl⟩
  exact h s hs

omit [IsProbabilityMeasure ν] in
theorem le_tv (hs : MeasurableSet S) : μ.real S - ν.real S ≤ tv μ ν := by
  refine le_csSup ⟨1,?_⟩ ⟨S,hs,rfl⟩
  rintro _ ⟨s,_,rfl⟩
  exact (sub_le_self _ measureReal_nonneg).trans measureReal_le_one

theorem tv_range (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    tv μ ν ∈ Icc (0:ℝ) 1 :=
  ⟨by simpa using (le_tv (μ:=μ) (ν:=ν) MeasurableSet.empty),
    tv_le fun _ _ => (sub_le_self _ measureReal_nonneg).trans measureReal_le_one⟩

theorem tv_swap (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    tv μ ν ≤ tv ν μ := by
  apply tv_le
  intro s hs
  have he := le_tv (μ:=ν) (ν:=μ) hs.compl
  rw [measureReal_compl hs,measureReal_compl hs,measureReal_univ_eq_one,measureReal_univ_eq_one] at he
  linarith

theorem tv_triangle (μ ν ρ : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [IsProbabilityMeasure ρ] :
    tv μ ρ ≤ tv μ ν+tv ν ρ := by
  exact tv_le fun _ hs => by linarith [le_tv (μ:=μ) (ν:=ν) hs,le_tv (μ:=ν) (ν:=ρ) hs]

theorem tv_eq_zero : tv μ ν = 0 ↔ μ = ν := by
  constructor
  · intro h
    ext s hs
    have hh := le_tv (μ:=μ) (ν:=ν) hs
    have hh' := (le_tv (μ:=ν) (ν:=μ) hs).trans (tv_swap ν μ)
    have he : μ.real s = ν.real s := by linarith
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ _) (measure_ne_top ν _)).mp he
  · rintro rfl
    exact le_antisymm (tv_le fun _ _ => sub_self _ |>.le) (tv_range μ μ).1

theorem separated (h : MeasurableSet S) (hx : μ.real S = 1) (hy : ν.real S = 0) :
    tv μ ν = 1 := by
  have hh := le_tv (μ:=μ) (ν:=ν) h
  rw [hx,hy,sub_zero] at hh
  exact le_antisymm (tv_range μ ν).2 hh

end RenewableSelfRevision.HistoricalInformation

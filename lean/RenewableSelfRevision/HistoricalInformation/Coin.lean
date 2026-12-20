import RenewableSelfRevision.HistoricalInformation.Signature
import RenewableSelfRevision.HistoricalInformation.Charts

noncomputable section
namespace RenewableSelfRevision.HistoricalInformation
open Real Set MeasureTheory Filter Topology
open scoped Classical
variable {X O V : Type*} [MeasurableSpace X] [MeasurableSpace O]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {μ : Measure X} [IsProbabilityMeasure μ]
    {F G : X → O} {f g : X → V} {A : Set X} {B r : ℝ} {n : ℕ}

theorem sync (hF : Measurable F) (hG : Measurable G)
    (h : ∀ x,x ∉ A → F x=G x) : tv (μ.map F) (μ.map G) ≤ μ.real A := by
  refine tv_le (fun s hs => ?_)
  rw [measureReal_def,measureReal_def,Measure.map_apply hF hs,Measure.map_apply hG hs]
  apply sub_le_iff_le_add.mpr
  rw [add_comm]
  have hh : F ⁻¹' s ⊆ G ⁻¹' s ∪ A := by
    intro x hx
    by_cases ha : x ∈ A
    · exact Or.inr ha
    exact Or.inl (show G x ∈ s from h x ha ▸ (show F x ∈ s from hx))
  exact (measureReal_mono hh).trans (measureReal_union_le _ _)

theorem ledger (hf : Integrable f μ) (hg : Integrable g μ)
    (ha : MeasurableSet A) (h : ∀ x,x ∉ A → f x=g x)
    (hd : ∀ x, ‖f x-g x‖ ≤ B) :
    ‖(∫ x,f x ∂μ) - (∫ x,g x ∂μ)‖ ≤ B * μ.real A := by
  rw [←integral_sub hf hg]
  calc
    _ ≤ ∫ x, ‖f x-g x‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ x, A.indicator (fun _ => B) x ∂μ := by
      apply integral_mono (hf.sub hg).norm ((integrable_const B).indicator ha)
      intro x;by_cases hx : x ∈ A
      · simpa [hx] using hd x
      simp [hx,h x hx]
    _ = _ := by rw [integral_indicator ha,setIntegral_const,smul_eq_mul,mul_comm]

theorem gate (hb : 0 ≤ B) (hF : Measurable F) (hG : Measurable G)
    (hf : Integrable f μ) (hg : Integrable g μ)
    (hd : ∀ x, ‖f x-g x‖ ≤ B)
    (C : Fin n → Set X) (hm : ∀ i, MeasurableSet (C i))
    (hc : ∀ i, μ.real (C i) ≤ r)
    (h : ∀ x,x ∉ ⋃ i,C i → F x=G x ∧ f x=g x) :
    tv (μ.map F) (μ.map G)+ ‖(∫ x,f x ∂μ) - (∫ x,g x ∂μ)‖ ≤
      n*((1+B)*r) := by
  have ha : μ.real (⋃ i,C i) ≤ n*r := by
    refine (measureReal_iUnion_fintype_le _).trans ((Finset.sum_le_sum (fun i _ => hc i)).trans ?_)
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hx := (sync (μ:=μ) (A:=⋃ i,C i) hF hG (fun x hh => (h x hh).1)).trans ha
  have hy := (ledger hf hg (MeasurableSet.iUnion hm) (fun x hh => (h x hh).2) hd).trans
    (mul_le_mul_of_nonneg_left ha hb)
  linarith

theorem crossing {d t : ℕ → ℝ} (ht : Tendsto t atTop (𝓝 0))
    (hd : ∀ n,d n ∈ Icc (0:ℝ) 1) (hu : ∀ n,d n ≤ 2*((1+B)*t n))
    {ω : ℝ → ℝ} (hω : ContinuousWithinAt ω (Icc 0 1) 0) (h0 : ω 0 = 0)
    (h : ∀ n, 2 ≤ ω (d n)) : False := by
  have hh := (ht.const_mul (1+B)).const_mul 2
  rw [mul_zero,mul_zero] at hh
  exact mismatch (squeeze_zero (fun n => (hd n).1) hu hh) hd hω h0 h

end RenewableSelfRevision.HistoricalInformation

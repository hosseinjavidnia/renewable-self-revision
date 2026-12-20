import RenewableSelfRevision.Learning.Attainment

noncomputable section
namespace RenewableSelfRevision.HistoricalInformation
open Real MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal Classical ProbabilityTheory

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {a b p c s v u e : ℝ} {S : Set X}

theorem two_point (ha : 0 < a) (hp : p < 1) :
    0 < a/(1-p) ∧ p*0+(1-p)*(a/(1-p))=a ∧
    ∀ B > 0, a/(1-p) ≤ B ↔ p ≤ 1-a/B := by
  have hh : 0 < 1-p := by linarith
  refine ⟨by positivity,by rw [mul_zero,zero_add,mul_div_cancel₀ _ hh.ne'],?_⟩
  intro B hB
  rw [div_le_iff₀ hh,le_sub_comm,div_le_iff₀ hB,mul_comm]

theorem downside {y : ℝ} (he : |u-v| ≤ e) (hg : b < u-c-e)
    (hy : -b ≤ y-v) : 0 < y-c := by linarith [(abs_le.mp he).2]

theorem coordinate {Y : X → ℝ} (ha : 0 < a) (hb : a < b)
    (he : |u-v| ≤ e) (hs : 0 ≤ s)
    (hg : s*sqrt (2*log (b/a)) < u-c-e)
    (hz : s = 0 → ∀ᵐ x ∂μ, 0 ≤ Y x-v)
    (ht : 0 < s → ∀ z > 0, μ.real {x | Y x-v ≤ -z} ≤ exp (-z^2/(2*s^2))) :
    μ.real {x | Y x-c ≤ 0} ≤ a/b := by
  have hb' := ha.trans hb
  rcases hs.eq_or_lt with h | h
  · have hh : μ {x | Y x-c ≤ 0} = 0 := by
      rw [←show μ {x | ¬ 0 < Y x-c} = μ {x | Y x-c ≤ 0} by simp]
      rw [←ae_iff]
      refine (hz h.symm).mono fun x hx => ?_
      exact downside (b:=0) he (by simpa [←h] using hg) (by simpa using hx)
    rw [measureReal_def,hh,ENNReal.toReal_zero];positivity
  have hl := log_pos ((one_lt_div ha).mpr hb)
  refine (measureReal_mono (fun x hx =>
    show Y x-v ≤ -(s*sqrt (2*log (b/a))) from le_of_not_gt fun h' =>
      (downside he hg h'.le).not_ge hx)).trans ((ht h _ (by positivity)).trans ?_)
  rw [mul_pow,sq_sqrt (by positivity),show -(s^2*(2*log (b/a)))/(2*s^2) =
    -log (b/a) by field_simp,exp_neg,exp_log (by positivity),inv_div]

omit [IsProbabilityMeasure μ] in
theorem components {m : ℕ} (hm : 0 < m) (A : Fin m → Set X)
    (ha : ∀ i, μ.real (A i) ≤ a/m) : μ.real (⋃ i,A i) ≤ a := by
  refine (measureReal_iUnion_fintype_le _).trans ((Finset.sum_le_sum (fun i _ => ha i)).trans ?_)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_div_cancel₀ _ (by positivity)]

theorem join {A G E : Set X} {q : X → ℝ} (ha : 0 ≤ a)
    (hb : μ.real (A ∩ Gᶜ) ≤ b) (he : E ⊆ A)
    (hc : μ.real (E ∩ G) = ∫ x in A ∩ G,q x ∂μ)
    (hi : IntegrableOn q (A ∩ G) μ) (hp : ∀ᵐ x ∂μ.restrict (A ∩ G), q x ≤ a) :
    μ.real E ≤ a+b := by
  have hu := integral_mono_ae hi (integrable_const _) hp
  rw [integral_const,measureReal_restrict_apply_univ,smul_eq_mul] at hu
  have hs : E ⊆ E ∩ G ∪ A ∩ Gᶜ := fun x hx => by
    by_cases h : x ∈ G
    · exact Or.inl ⟨hx,h⟩
    exact Or.inr ⟨he hx,h⟩
  refine (measureReal_mono hs).trans ((measureReal_union_le _ _).trans (add_le_add ?_ hb))
  exact hc.le.trans (hu.trans (mul_le_of_le_one_left ha measureReal_le_one))

theorem exits (A : ℕ → Set X) (budget : ℕ → ℝ) (hb : ∀ i, μ.real (A i) ≤ budget i) :
    (∀ n, μ.real (⋃ i ∈ Finset.range n,A i) ≤ ∑ i ∈ Finset.range n,budget i) ∧
    (∀ r : ℝ, (∀ n, ∑ i ∈ Finset.range n,budget i ≤ r) → μ.real (⋃ i,A i) ≤ r) :=
  ⟨fun n => (measureReal_biUnion_finset_le (Finset.range n) _).trans (Finset.sum_le_sum (fun i _ => hb i)),
    fun _ => RenewableSelfRevision.Learning.spending _ _ hb⟩

end RenewableSelfRevision.HistoricalInformation

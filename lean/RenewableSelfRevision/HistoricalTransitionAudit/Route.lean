import RenewableSelfRevision.HistoricalTransitionAudit.Law

noncomputable section
namespace RenewableSelfRevision.HistoricalTransitionAudit.Flux
open Predictor Matrix MeasureTheory Set Real Finset HistoricalDynamics Filter Topology
open scoped Matrix Matrix.Norms.Operator Classical ENNReal NNReal
variable {S Y : Type} [Fintype S] [Fintype Y]
    {G : Matrix S S ℝ} {B : Matrix S Y ℝ} {i j : S} {t : ℝ} {a : ℝ}
    {ρ : Measure ℝ} [IsFiniteMeasure ρ] {r : Y → ℝ} {v : S → ℝ}

omit [Fintype S] in
theorem lift {i j : S} (ha : 0 < a) :
    Sparse.reach G i j ↔ Sparse.reach (Step G a) i j := by
  constructor
  · intro h
    induction h with
    | refl => exact .refl
    | @tail x y _ hh ih =>
      apply ih.tail
      change 0 < G x y at hh
      simp only [Sparse.edge,Step,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
      split <;> positivity
  intro h
  induction h with
  | refl => exact .refl
  | @tail x y _ hh ih =>
    by_cases he : x=y
    · exact he ▸ ih
    simp only [Sparse.edge,Step,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,
      if_neg he,zero_add] at hh
    exact ih.tail (pos_of_mul_pos_right hh (inv_pos.mpr ha).le)

theorem flowRoute (hk : Killed G) (ht : 0 < t) :
    0 < flow G t i j ↔ Sparse.reach G i j := by
  let c := ‖G‖+1
  have hc : 0 < c := by unfold c;positivity
  have hp := hk.uniform hc (fun k => (diagonal_le _ _).trans (lt_add_one _).le)
  rw [lift hc]
  refine ⟨?_, HistoricalSignalAudit.Bonds.positive hc ht hp i j⟩
  contrapose!
  intro hn
  have he (n : ℕ) : (Step G c ^ n) i j = 0 :=
    le_antisymm (le_of_not_gt (fun h => hn (Sparse.pos_reach hp.nn _ h))) ((hp.pow n).nn i j)
  have hh := HistoricalSignalAudit.Occupation.entry hc G i j t
  simp_rw [he,mul_zero] at hh
  exact (hh.unique hasSum_zero).le

theorem positive (hk : Killed G) (hb : ∀ j y,0 ≤ B j y) (hr : ∀ y,0 ≤ r y)
    (ht : 0 < t) :
    0 < (flow G t *ᵥ (B *ᵥ r)) i ↔ ∃ j y,Sparse.reach G i j ∧ 0 < B j y ∧ 0 < r y := by
  have hx := (hk.subkernel ht.le).nn
  have hv := vector hb hr
  constructor
  · intro h
    obtain ⟨j,_,hj⟩ := (sum_pos_iff_of_nonneg
      (fun j _ => mul_nonneg (hx i j) (hv j))).mp h
    have hu := pos_of_mul_pos_right hj (hx i j)
    obtain ⟨y,_,hy⟩ := (sum_pos_iff_of_nonneg
      (fun y _ => mul_nonneg (hb j y) (hr y))).mp hu
    exact ⟨j,y,(flowRoute hk ht).mp (pos_of_mul_pos_left hj (hv j)),
      pos_of_mul_pos_left hy (hr y),pos_of_mul_pos_right hy (hb j y)⟩
  rintro ⟨j,y,h,hj,hy⟩
  exact (sum_pos_iff_of_nonneg (fun j _ => mul_nonneg (hx i j) (hv j))).mpr
    ⟨j,mem_univ _,mul_pos ((flowRoute hk ht).mpr h) ((sum_pos_iff_of_nonneg
      (fun y _ => mul_nonneg (hb j y) (hr y))).mpr ⟨y,mem_univ _,mul_pos hj hy⟩)⟩

omit [IsFiniteMeasure ρ] in
theorem accessible (hk : Killed G) (hb : ∀ j y,0 ≤ B j y) (hr : ∀ y,0 ≤ r y)
    (hh : ∀ t ≥ 0,ρ.real (Iic t)=∑ y,flow (extended G B) t (.inl i) (.inr y)*r y)
    (ht : 0 < t) :
    0 < ρ.real (Iic t) ↔ ∃ j y,Sparse.reach G i j ∧ 0 < B j y ∧ 0 < r y := by
  rw [hh t ht.le,scores]
  have hc : Continuous (flow G) := continuous_iff_continuousAt.mpr
    (fun s => (backward G s).continuousAt)
  have he : Continuous (fun s => (flow G s *ᵥ (B *ᵥ r)) i) := (row _ _).continuous.comp hc
  constructor
  · contrapose!
    intro h
    rw [intervalIntegral.integral_of_le ht.le]
    apply integral_nonpos_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    exact le_of_not_gt fun h' => by
      obtain ⟨j,y,hj,hy,hr'⟩ := (positive hk hb hr hu.1).mp h'
      exact hr'.not_ge (h j y hj hy)
  exact fun h => intervalIntegral.integral_pos ht he.continuousOn
    (fun s hs => sign hk (vector hb hr) i s hs.1.le)
    ⟨t,Set.right_mem_Icc.mpr ht.le,(positive hk hb hr ht).mpr h⟩

theorem green (hk : Killed G) (hv : ∀ j,0 ≤ v j) (hq : IsUnit (-G).det) :
    ∀ x,0 ≤ ((-G)⁻¹ *ᵥ v) x := by
  intro x
  rw [←(HistoricalSignalAudit.Occupation.computed hq hk x v).2]
  exact integral_nonneg_of_ae ((ae_restrict_mem measurableSet_Ioi).mono
    fun t ht => sign hk hv x t ht.le)

variable [Nonempty S]

theorem conditional (hk : Killed G) (hv : ∀ j,0 ≤ v j)
    (ht : ∀ i,Tendsto (fun n : ℕ => ∑ j,flow G n i j) atTop (𝓝 0))
    (hl : ρ = (volume.restrict (Ioi 0)).withDensity (density G i v))
    (hp : 0 < ρ.real Set.univ) {h : ℝ} (hh : 0 ≤ h) :
    (∫⁻ t, ENNReal.ofReal h + ENNReal.ofReal t ∂ρ).toReal / ρ.real Set.univ =
      h + (((-G)⁻¹ ^ 2 *ᵥ v) i) / (((-G)⁻¹ *ᵥ v) i) := by
  obtain ⟨_,_,hu⟩ := contracts hk ht
  have hq := regular G hu
  have hn : 0 ≤ (((-G)⁻¹ ^ 2 *ᵥ v) i) := by
    rw [pow_two,←mulVec_mulVec]
    exact green hk (green hk hv hq) hq i
  rw [lintegral_add_left measurable_const,lintegral_const,firstMoment hk hv ht hl,
    ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top ρ _))
      ENNReal.ofReal_ne_top,ENNReal.toReal_mul,ENNReal.toReal_ofReal hh,
    ENNReal.toReal_ofReal hn,←measureReal_def,add_div,mul_div_cancel_right₀ _ hp.ne',
    mass hk hv hq hl]

end RenewableSelfRevision.HistoricalTransitionAudit.Flux

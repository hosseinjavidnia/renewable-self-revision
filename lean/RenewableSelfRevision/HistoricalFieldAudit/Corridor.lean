import RenewableSelfRevision.HistoricalFieldAudit.Maximal

/-! A bound for the full compact interval, with the original field's mode constants. -/
noncomputable section
namespace RenewableSelfRevision.HistoricalFieldAudit.Mode
open ProbabilityTheory MeasureTheory
open scoped NNReal
variable (m : Mode)

theorem grid_bound {b : ℝ} (hb : 0 ≤ b) {T : ℝ≥0} (ht : 0 < T)
    (S : Finset ℝ≥0) (hs : ∀ s ∈ S, s ≤ T) :
    gaussianLimit.real (m.grid (m.σ*b) S) ≤ 2 * Real.exp (-(b^2/(2*T))) := by
  let H := Real.exp (b^2/(2*T)) / 2
  let u := b / (m.σ*T)
  have he := m.hs
  have hu : 0 ≤ u := by unfold u; positivity
  have hh : ∀ s ≤ T, ∀ ω : Ω, m.σ*b < |m.Z s ω| → H ≤ m.test u s ω := by
    intro s hst ω hw
    have le : b^2/(2*T) ≤ -(m.σ^2*s*u^2/2) + |u*m.Z s ω| := by
      rw [abs_mul,abs_of_nonneg hu]
      calc
        _ = -(m.σ^2*T*u^2/2) + u*(m.σ*b) := by unfold u; field_simp; ring
        _ ≤ _ := by gcongr
    unfold H test
    rw [← Real.cosh_abs,Real.cosh_eq,mul_div_assoc',mul_add,← Real.exp_add]
    exact div_le_div_of_nonneg_right ((Real.exp_le_exp.mpr le).trans
      (le_add_of_nonneg_right (by positivity))) (by norm_num)
  have e := m.grid_optional hh S T hs le_rfl
  have hnon : 0 ≤ ∫ ω in (m.grid (m.σ*b) S)ᶜ, m.test u T ω ∂gaussianLimit :=
    integral_nonneg fun ω => (m.test_pos u T ω).le
  have eh : 0 < H := by unfold H; positivity
  apply le_of_mul_le_mul_right _ eh
  have h1 : 2 * Real.exp (-(b^2/(2*T))) * H = 1 := by
    unfold H
    rw [Real.exp_neg]; field_simp
  rw [h1]
  linarith only [e,hnon]

def bad (T : ℝ≥0) (b : ℝ) : Set Ω := {ω | ∃ s ≤ T, b < |m.Z s ω|}

theorem bad_eq (T : ℝ≥0) (b : ℝ) :
    m.bad T b = raw ⁻¹' (⋃ s ∈ Set.Iic T, m.cross b s) := by
  ext ω
  simp [bad,Z,cross,raw]

theorem bad_meas (T : ℝ≥0) (b : ℝ) : MeasurableSet (m.bad T b) := by
  rw [m.bad_eq]
  exact raw_measurable (isOpen_iUnion fun s => isOpen_iUnion fun _ => m.open_cross b s).measurableSet

theorem maximal {b : ℝ} (hb : 0 ≤ b) {T : ℝ≥0} (ht : 0 < T) :
    gaussianLimit.real (m.bad T (m.σ*b)) ≤ 2 * Real.exp (-(b^2/(2*T))) := by
  obtain ⟨J,hJ,hcount,he⟩ := TopologicalSpace.isOpen_biUnion_countable (Set.Iic T)
    (m.cross (m.σ*b)) (fun s _ => m.open_cross _ s)
  letI : Countable J := hcount.to_subtype
  let F (I : Finset J) := m.grid (m.σ*b) (I.image Subtype.val)
  have hF : Monotone F := by
    intro I K hIK
    exact Set.preimage_mono (Set.biUnion_subset_biUnion_left (Finset.image_subset_image hIK))
  have eF : m.bad T (m.σ*b) = ⋃ I : Finset J, F I := by
    rw [m.bad_eq,← he]
    ext ω
    simp only [F,grid,Set.mem_preimage,Set.mem_iUnion,Finset.mem_image]
    constructor
    · rintro ⟨s,hs,hw⟩
      exact ⟨{⟨s,hs⟩},s,⟨⟨s,hs⟩,by simp,rfl⟩,hw⟩
    · rintro ⟨I,s,⟨i,_,rfl⟩,hw⟩
      exact ⟨_,i.property,hw⟩
  apply ENNReal.toReal_le_of_le_ofReal (by positivity)
  rw [eF,hF.measure_iUnion]
  refine iSup_le fun I => ?_
  rw [← ENNReal.ofReal_toReal (measure_ne_top gaussianLimit (F I))]
  refine ENNReal.ofReal_le_ofReal (m.grid_bound hb ht _ ?_)
  intro s hs
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hs
  exact hJ i.property

end RenewableSelfRevision.HistoricalFieldAudit.Mode

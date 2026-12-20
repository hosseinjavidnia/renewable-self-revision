import RenewableSelfRevision.HistoricalSignalAudit.Density

noncomputable section
namespace RenewableSelfRevision.HistoricalSignalAudit.Circle
open ProbabilityTheory MeasureTheory Real Set
open scoped NNReal Classical ENNReal

variable {p c : ℝ} {v : ℝ≥0} {A : Set ℝ}

def strip (p : ℝ) (A : Set ℝ) (n : ℤ) := (fun x => x-n • p) ⁻¹' (A ∩ Ico 0 p)

theorem strips (hp : 0 < p) (A : Set ℝ) :
    toIcoMod hp 0 ⁻¹' A = ⋃ n : ℤ,strip p A n := by
  ext x
  constructor
  · intro hx
    apply mem_iUnion.mpr
    refine ⟨toIcoDiv hp 0 x,?_⟩
    rw [strip,mem_preimage,self_sub_toIcoDiv_zsmul]
    exact ⟨hx,toIcoMod_mem_Ico' hp x⟩
  intro hx
  obtain ⟨n,hn⟩ := mem_iUnion.mp hx
  have hh : x-n • p ∈ Ico (0:ℝ) (0+p) := by simpa using hn.2
  have he := toIcoDiv_eq_of_sub_zsmul_mem_Ico hp hh
  rw [mem_preimage,← self_sub_toIcoDiv_zsmul,he]
  exact hn.1

theorem pair (hp : 0 < p) (A : Set ℝ) : Pairwise (Function.onFun Disjoint (strip p A)) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro x hi hj
  have hx (n : ℤ) (h : x ∈ strip p A n) : toIcoDiv hp 0 x=n :=
    toIcoDiv_eq_of_sub_zsmul_mem_Ico hp (by simpa using h.2)
  exact hij ((hx i hi).symm.trans (hx j hj))

theorem stripMeas (p : ℝ) (h : MeasurableSet A) (n : ℤ) : MeasurableSet (strip p A n) :=
  (measurable_id.sub measurable_const) (h.inter measurableSet_Ico)

theorem wrapped (hp : 0 < p) : Measurable (toIcoMod hp 0) := by
  intro A h
  rw [strips]
  exact MeasurableSet.iUnion (stripMeas p h)

theorem translate (p x : ℝ) (hv : 0 < v) (h : MeasurableSet A) (n : ℤ) :
    gaussianReal x v (strip p A n) =
    ∫⁻ y in A ∩ Ico 0 p,ENNReal.ofReal (gaussianPDFReal 0 v (y-x+n*p)) := by
  rw [gaussianReal_apply _ hv.ne',←lintegral_indicator (stripMeas p h n),
    ←lintegral_indicator (h.inter measurableSet_Ico),
    ←lintegral_add_right_eq_self ((strip p A n).indicator (gaussianPDF x v)) (n • p)]
  apply lintegral_congr
  intro y
  have he : y+n • p ∈ strip p A n ↔ y ∈ A ∩ Ico 0 p := by simp [strip]
  by_cases hy : y ∈ A ∩ Ico 0 p
  · rw [indicator_of_mem hy,indicator_of_mem (he.mpr hy)]
    simp only [gaussianPDF,gaussianPDFReal,sub_zero,zsmul_eq_mul]
    ring_nf
  rw [indicator_of_notMem hy,indicator_of_notMem (mt he.mp hy)]

theorem density (hp : 0 < p) (hv : 0 < v) (x : ℝ) (h : MeasurableSet A) :
    (gaussianReal x v).map (toIcoMod hp 0) A =
      ∫⁻ y in A ∩ Ico 0 p,ENNReal.ofReal (heat p v (y-x)) := by
  rw [Measure.map_apply (wrapped hp) h,strips,measure_iUnion (pair hp A) (stripMeas p h)]
  simp_rw [translate p x hv h]
  rw [←lintegral_tsum (f:=fun n : ℤ => fun y => ENNReal.ofReal
    (gaussianPDFReal 0 v (y-x+n*p))) (fun _ => by fun_prop)]
  apply lintegral_congr
  intro y
  exact (ENNReal.ofReal_tsum_of_nonneg (fun _ => gaussianPDFReal_nonneg _ _ _)
    (series hp hv _)).symm

theorem bound (hp : 0 < p) (hv : 0 < v) (x : ℝ) (h : MeasurableSet A)
    (hl : ∀ z,c ≤ heat p v z) :
    ENNReal.ofReal c * volume (A ∩ Ico 0 p) ≤
      (gaussianReal x v).map (toIcoMod hp 0) A := by
  rw [density hp hv x h,←setLIntegral_const]
  exact lintegral_mono fun _ => ENNReal.ofReal_le_ofReal (hl _)

end RenewableSelfRevision.HistoricalSignalAudit.Circle

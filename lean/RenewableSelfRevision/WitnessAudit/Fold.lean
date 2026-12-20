import RenewableSelfRevision.HistoricalSignalAudit.Wrap

noncomputable section
namespace RenewableSelfRevision.WitnessAudit.Reflection
open MeasureTheory ProbabilityTheory Set Real HistoricalSignalAudit.Circle
open scoped ENNReal NNReal
variable {L : ℝ} {v : ℝ≥0}

def angle (L z : ℝ) := min z (2*L-z)
def face (hL : 0 < L) := angle L ∘ toIcoMod (show 0 < 2*L by positivity) 0

def kernel (L : ℝ) (v : ℝ≥0) (x y : ℝ) :=
  ENNReal.ofReal (heat (2*L) v (y-x)) + ENNReal.ofReal (heat (2*L) v (y+x))

theorem even (P : ℝ) (v : ℝ≥0) (x : ℝ) : heat P v (-x) = heat P v x := by
  unfold heat
  rw [←Equiv.tsum_eq (Equiv.neg ℤ) (fun n : ℤ => gaussianPDFReal 0 v (x+n*P))]
  refine tsum_congr fun n => ?_
  simp [gaussianPDFReal]
  ring_nf
  exact Or.inl trivial

theorem symmetry (L : ℝ) (v : ℝ≥0) (x y : ℝ) : kernel L v x y = kernel L v y x := by
  rw [kernel,kernel,← even _ _ (y-x),neg_sub,add_comm y x]

theorem measurable (hL : 0 < L) (hv : 0 < v) : Measurable (Function.uncurry (kernel L v)) := by
  have hh := (continuous_heat (show 0 < 2*L by positivity) hv).measurable
  exact (hh.comp (measurable_snd.sub measurable_fst)).ennreal_ofReal.add
    (hh.comp (measurable_snd.add measurable_fst)).ennreal_ofReal

theorem positive (hL : 0 < L) (hv : 0 < v) (x y : ℝ) : 0 < kernel L v x y := by
  obtain ⟨c,hc,_,hm⟩ := minimum (show 0 < 2*L by positivity) hv
  exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (hc.trans_le (hm.2 ⟨y-x,rfl⟩)))
    le_self_add

theorem bound (hL : 0 < L) (z : ℝ) : face hL z ∈ Icc 0 L := by
  have h := toIcoMod_mem_Ico' (show 0 < 2*L by positivity) z
  let x := toIcoMod (show 0 < 2*L by positivity) 0 z
  change angle L x ∈ Icc 0 L
  change x ∈ Ico 0 (2*L) at h
  refine ⟨le_min h.1 (sub_nonneg.mpr h.2.le),min_le_iff.mpr ?_⟩
  rcases le_total x L with hx|hx
  · exact Or.inl hx
  · exact Or.inr (by linarith)

theorem measurable_face (hL : 0 < L) : Measurable (face hL) :=
  (measurable_id.min (measurable_const.sub measurable_id)).comp (wrapped _)

theorem reflect (g : ℝ → ℝ≥0∞) (L : ℝ) :
    (∫⁻ y in Ico L (2*L), g y) = ∫⁻ y in Icc 0 L, g (2*L-y) := by
  rw [←lintegral_indicator measurableSet_Ico,←lintegral_sub_left_eq_self _ (2*L),
    ←restrict_Ioc_eq_restrict_Icc,←lintegral_indicator measurableSet_Ioc]
  apply lintegral_congr
  intro x
  have hx : 2*L-x ∈ Ico L (2*L) ↔ x ∈ Ioc 0 L := by
    simp only [mem_Ico,mem_Ioc]
    constructor <;> rintro ⟨ha,hb⟩ <;> constructor <;> linarith
  by_cases ht : x ∈ Ioc 0 L
  · rw [indicator_of_mem ht,indicator_of_mem (hx.mpr ht)]
  rw [indicator_of_notMem ht,indicator_of_notMem (mt hx.mp ht)]

theorem folded (hL : 0 < L) (hv : 0 < v) (x : ℝ) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ y, f (face hL y) ∂gaussianReal x v) =
      ∫⁻ y in Icc 0 L, kernel L v x y * f y := by
  have hp : 0 < 2*L := by positivity
  let d := fun y => ENNReal.ofReal (heat (2*L) v (y-x))
  have hd : Measurable d :=
    ((continuous_heat hp hv).measurable.comp (measurable_id.sub measurable_const)).ennreal_ofReal
  have hm : (gaussianReal x v).map (toIcoMod hp 0) =
      (volume.restrict (Ico 0 (2*L))).withDensity d := by
    ext A hA
    rw [withDensity_apply _ hA,Measure.restrict_restrict hA,density hp hv x hA]
  have ha : Measurable (fun y => f (angle L y)) :=
    hf.comp (measurable_id.min (measurable_const.sub measurable_id))
  have hdis : Disjoint (Ico 0 L) (Ico L (2*L)) :=
    Set.disjoint_left.mpr fun _ hy ht => (not_le.mpr hy.2) ht.1
  change (∫⁻ y, f (angle L (toIcoMod hp 0 y)) ∂gaussianReal x v) = _
  rw [←lintegral_map ha (wrapped hp),hm,lintegral_withDensity_eq_lintegral_mul _ hd ha,
    ←Ico_union_Ico_eq_Ico hL.le (show L ≤ 2*L by linarith),lintegral_union measurableSet_Ico hdis,
    reflect,restrict_Ico_eq_restrict_Icc]
  simp only [kernel,add_mul]
  rw [lintegral_add_left (hd.mul hf)]
  congr 1
  · refine setLIntegral_congr_fun measurableSet_Icc (fun y hy => ?_)
    have he : angle L y = y := min_eq_left (by linarith [hy.2])
    rw [Pi.mul_apply,he]
  refine setLIntegral_congr_fun measurableSet_Icc (fun y hy => ?_)
  have he : angle L (2*L-y) = y := by
    unfold angle
    rw [sub_sub_cancel,min_eq_right (by linarith [hy.2])]
  have hs := periodic (2*L) v (-(y+x)) 1
  rw [one_smul,even,show -(y+x)+2*L = 2*L-y-x by ring] at hs
  rw [Pi.mul_apply,he]
  simp only [d,hs]
end RenewableSelfRevision.WitnessAudit.Reflection

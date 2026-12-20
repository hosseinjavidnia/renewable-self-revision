import RenewableSelfRevision.HistoricalFieldAudit.BridgeBound

/-! A quantitative common measure from a single exact-count sector for each initial phase. -/
noncomputable section
namespace RenewableSelfRevision.HistoricalFieldAudit
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal

theorem phase_count (x z : ZMod 6) : ∃ l : ℕ, l ≤ 5 ∧ x + l = z := by
  refine ⟨(z-x).val,by have := (z-x).val_lt; omega,?_⟩
  rw [ZMod.natCast_zmod_val,add_sub_cancel]

def ordered (l : ℕ) : Set (Fin l → ℝ) :=
  {u | (∀ i, u i ∈ Ioo (0:ℝ) 1) ∧ StrictMono u}
def slots (l : ℕ) : Set (Fin l → ℝ) :=
  univ.pi (fun i => Ioo ((i.val:ℝ)/6) (((i.val:ℝ)+1)/6))

theorem slots_sub {l : ℕ} (hl : l ≤ 5) : slots l ⊆ ordered l := by
  intro u hu
  have h (i : Fin l) := hu i (mem_univ i)
  constructor
  · intro i
    have h1 : (i.val:ℝ) < 5 := by exact_mod_cast i.isLt.trans_le hl
    constructor <;> linarith [(h i).1,(h i).2, Nat.cast_nonneg (α:=ℝ) i.val]
  intro i j hij
  have hh : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast (show i.val+1 ≤ j.val from hij)
  linarith [(h i).2,(h j).1]

theorem slots_meas (l) : MeasurableSet (slots l) :=
  MeasurableSet.pi Set.countable_univ fun _ _ => measurableSet_Ioo

theorem slots_lower {l : ℕ} (hl : l ≤ 5) :
    ENNReal.ofReal (1/6) ^ 5 ≤ volume (slots l) := by
  unfold slots
  rw [volume_pi_pi]
  have e (i : Fin l) : volume (Ioo ((i.val:ℝ)/6) (((i.val:ℝ)+1)/6)) = ENNReal.ofReal (1/6) := by
    rw [Real.volume_Ioo]; congr 1; ring
  simp only [e,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  exact pow_le_pow_of_le_one (zero_le _) (by norm_num) hl

def weight {ι : Type*} (l : ℕ) (H : (ι → Path) → ℝ) (r : ℝ)
    (g : (ι → Path) → Fin l → ℝ) (p : (ι → ℝ) × (ι → Path)) :=
  ENNReal.ofReal (Real.exp (-(H p.2)) * (∏ i, r * g p.2 i))

def floorWeight (r η : ℝ) := Real.exp (-r) * min 1 (r*η) ^ 5

theorem weight_lower {ι : Type*} {l : ℕ} (hl : l ≤ 5) {H : (ι → Path) → ℝ} {r η : ℝ}
    (hr : 0 < r) (he : 0 < η) {g : (ι → Path) → Fin l → ℝ}
    (y : ι → ℝ) {v : ι → Path} (hh : H v ≤ r) (hg : ∀ i, η ≤ g v i) :
    ENNReal.ofReal (floorWeight r η) ≤ weight l H r g (y,v) := by
  apply ENNReal.ofReal_le_ofReal
  dsimp only [floorWeight]
  have hp := le_min (show (0:ℝ) ≤ 1 by norm_num) (mul_pos hr he).le
  apply mul_le_mul (Real.exp_le_exp.mpr (neg_le_neg hh)) _ (by positivity) (Real.exp_pos _).le
  refine (pow_le_pow_of_le_one hp (min_le_left ..) hl).trans ?_
  have h1 := Finset.prod_le_prod (s:=Finset.univ) (fun _ : Fin l => fun _ => hp)
    (g:=fun i => r*g v i) (fun i _ => (min_le_right ..).trans (mul_le_mul_of_nonneg_left (hg i) hr.le))
  simpa using h1

variable {ι E : Type*} [Fintype ι] [MeasurableSpace E]
  (m : ι → Mode) (B : ι → ℝ) (r η : ℝ) (e : (ι → ℝ) → E)

def cube (ι : Type*) : Set (ι → ℝ) := univ.pi (fun _ => Icc (-1) 1)
theorem cube_meas (ι : Type*) [Fintype ι] : MeasurableSet (cube ι) :=
  MeasurableSet.pi Set.countable_univ fun _ _ => measurableSet_Icc

def floorDensity := ENNReal.ofReal (boxDensity m 1 B) *
  (ENNReal.ofReal (floorWeight r η) * ENNReal.ofReal (3/4))

def component : Measure E := ((ENNReal.ofReal (1/6) ^ 5) * floorDensity m B r η) •
  ((volume.restrict (cube ι)).map e)

theorem component_positive (hr : 0 < r) (he : 0 < η) (hm : Measurable e) :
    0 < (component m B r η e).real univ := by
  have hd : 0 < boxDensity m 1 B := density_pos m 1 zero_lt_one _ _
  have hw : 0 < floorWeight r η := by unfold floorWeight; positivity
  rw [component,measureReal_def,Measure.smul_apply,smul_eq_mul,Measure.map_apply hm .univ,
    preimage_univ,Measure.restrict_apply_univ,cube,volume_pi_pi]
  simp only [floorDensity,Real.volume_Icc,Finset.prod_const,ENNReal.toReal_mul,ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hd.le,ENNReal.toReal_ofReal hw.le,
    ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 1/6),
    ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 3/4),
    ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 1 - -1)]
  positivity

theorem minorize [Nonempty ι] (hm : Measurable e)
    {l : ℕ} (hl : l ≤ 5) (b : (Fin l → ℝ) → ι → Path)
    (F : (Fin l → ℝ) → (ι → ℝ) × (ι → Path) → ℝ≥0∞)
    (hF : ∀ u ∈ ordered l, Measurable (F u))
    (hb : ∀ u ∈ ordered l, ∀ i s, s ≤ 1 → |b u i s| ≤ B i)
    (hW : ∀ u ∈ ordered l, ∀ y, ∀ v : ι → Path,
      (∀ i s, |v i s| ≤ bridgeRadius m 1 B i) →
        ENNReal.ofReal (floorWeight r η) ≤ F u (y,v))
    (P : Measure E)
    (hterm : ∀ A, MeasurableSet A →
      (∫⁻ u in ordered l, ∫⁻ y in e ⁻¹' A, joint m 1 (b u) (F u) y) ≤ P A) :
    component m B r η e ≤ P := by
  refine Measure.le_iff.mpr fun A hA => ?_
  let U := (e ⁻¹' A) ∩ cube ι
  have hu : MeasurableSet U := (hm hA).inter (cube_meas ι)
  rw [component,Measure.smul_apply,smul_eq_mul,Measure.map_apply hm hA,
    Measure.restrict_apply (hm hA),mul_assoc,mul_comm (ENNReal.ofReal (1/6)^5)]
  refine (mul_le_mul' le_rfl (slots_lower hl)).trans ?_
  rw [← setLIntegral_const]
  refine le_trans ?_ (hterm A hA)
  refine le_trans ?_ (lintegral_mono_set (slots_sub hl))
  refine setLIntegral_mono' (slots_meas l) (fun u hu' => ?_)
  have ho := slots_sub hl hu'
  rw [← setLIntegral_const]
  refine le_trans ?_ (lintegral_mono_set (show U ⊆ e ⁻¹' A from inter_subset_left))
  exact setLIntegral_mono' hu (fun y hy => joint_lower m 1 zero_lt_one (b u) (hb u ho)
    (fun i => abs_le.mpr (hy.2 i (mem_univ i))) (F u) (hF u ho) (hW u ho y))

end RenewableSelfRevision.HistoricalFieldAudit

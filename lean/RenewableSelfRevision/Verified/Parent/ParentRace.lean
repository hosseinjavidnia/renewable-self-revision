import Mathlib.Probability.Distributions.Exponential
import Mathlib.Probability.Independence.InfinitePi

noncomputable section
namespace RenewableSelfRevision.Parent
open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal Classical

/-- In a product of possibly different laws the singled-out coordinate and every
injectively reindexed collection of the others form a fresh product. -/
theorem split {I J X : Type*} [MeasurableSpace X] (m : I → Measure X)
    [∀ i, IsProbabilityMeasure (m i)] (i : I) (g : J → I)
    (hg : Function.Injective g) (ho : ∀ j, g j ≠ i) :
    MeasurePreserving (fun w : I → X => (w i,fun j => w (g j)))
      (Measure.infinitePi m) ((m i).prod (Measure.infinitePi (fun j => m (g j)))) := by
  let M := Measure.infinitePi m
  let x (k : I) (w : I → X) := w k
  let y (w : I → X) (j : J) := w (g j)
  let a (k : I) := MeasurableSpace.comap (x k) inferInstance
  have mx (k : I) : Measurable (x k) := measurable_pi_apply k
  have my : Measurable y := measurable_pi_lambda _ (fun j => mx (g j))
  have hi : iIndepFun x M :=
    iIndepFun_infinitePi (μ:=m) (X:=fun _ => id) (fun _ => measurable_id)
  have hn : Disjoint {i} (Set.range g) := Set.disjoint_singleton_left.mpr
    (by rintro ⟨j,h⟩;exact ho j h)
  have hc : Indep (⨆ k ∈ ({i}:Set I),a k) (⨆ k ∈ Set.range g,a k) M :=
    indep_iSup_of_disjoint (fun k => (mx k).comap_le) hi hn
  have hd : Measurable[⨆ k ∈ Set.range g,a k] y := by
    refine (@measurable_pi_iff _ _ _ (⨆ k ∈ Set.range g,a k) _ y).mpr ?_
    intro j
    exact Measurable.of_comap_le (le_iSup₂_of_le (g j) (Set.mem_range_self j) le_rfl)
  have hf : IndepFun (x i) y M :=
    indep_of_indep_of_le_right (indep_of_indep_of_le_left hc
      (le_iSup₂_of_le i (mem_singleton i) le_rfl)) hd.comap_le
  have he (k : I) : M.map (x k) = m k := (measurePreserving_eval_infinitePi m k).map_eq
  have ht := (iIndepFun_iff_map_fun_eq_infinitePi_map
    (X:=fun j => x (g j)) (fun j => mx (g j))).mp (hi.precomp hg)
  simp only [he] at ht
  refine ⟨(mx i).prodMk my,?_⟩
  exact ((indepFun_iff_map_prod_eq_prod_map_map (mx i).aemeasurable my.aemeasurable).mp hf).trans
    (congrArg₂ Measure.prod (he i) ht)

theorem tail {r t : ℝ} (hr : 0 < r) (ht : 0 ≤ t) :
    expMeasure r (Ioi t) = ENNReal.ofReal (exp (-(r*t))) := by
  haveI := isProbabilityMeasure_expMeasure hr
  have hs : (expMeasure r).real (Ioi t) = exp (-(r*t)) := by
    rw [←compl_Iic,measureReal_compl measurableSet_Iic,←cdf_eq_real,cdf_expMeasure_eq hr,
      if_pos ht,measureReal_univ_eq_one]
    ring
  exact (ENNReal.ofReal_toReal (measure_ne_top (expMeasure r) (Ioi t))).symm.trans
    (congrArg ENNReal.ofReal hs)

abbrev Rate (J : Type*) := J → {x : ℝ // 0 < x}

def clocks {J : Type*} (r : Rate J) (j : J) := expMeasure (r j).1

instance {J : Type*} (r : Rate J) (j : J) : IsProbabilityMeasure (clocks r j) :=
  isProbabilityMeasure_expMeasure (r j).2

def row {J : Type*} (r : Rate J) := Measure.infinitePi (clocks r)
instance {J : Type*} (r : Rate J) : IsProbabilityMeasure (row r) := by
  unfold row; infer_instance

variable {J : Type*}

def beats (J : Type*) (B : Set ℝ) :=
  {z : ℝ × (J → ℝ) | z.1 ∈ B ∧ ∀ j, z.1 < z.2 j}

theorem beats_meas [Countable J] {B : Set ℝ} (hB : MeasurableSet B) :
    MeasurableSet (beats J B) := by
  unfold beats
  rw [setOf_and,setOf_forall]
  exact (measurable_fst hB).inter
    (MeasurableSet.iInter (fun j => measurableSet_lt measurable_fst
      ((measurable_pi_apply j).comp measurable_snd)))

theorem section_mass [Fintype J] (r : Rate J) {t : ℝ} (ht : 0 ≤ t)
    {B : Set ℝ} (htB : t ∈ B) :
    row r (Prod.mk t ⁻¹' beats J B) =
      ENNReal.ofReal (exp (-((∑ j, (r j).1)*t))) := by
  have he : Prod.mk t ⁻¹' beats J B = Set.pi univ (fun _ : J => Ioi t) := by
    ext x; simp [beats,htB]
  rw [row,he,Measure.infinitePi_eq_pi,Measure.pi_pi]
  simp_rw [clocks,tail (Subtype.property (r _)) ht]
  rw [Finset.sum_mul,← Finset.sum_neg_distrib,Real.exp_sum]
  exact (ENNReal.ofReal_prod_of_nonneg (fun _ _ => (exp_pos _).le)).symm

theorem density [Fintype J] (r : Rate J) {a R : ℝ} (ha : 0 < a)
    (hR : 0 < R) (he : (∑ j, (r j).1)+a=R) (B : Set ℝ) (t : ℝ) :
    exponentialPDF a t * row r (Prod.mk t ⁻¹' beats J B) =
      ENNReal.ofReal (a/R) * B.indicator (exponentialPDF R) t := by
  by_cases ht : 0 ≤ t
  · by_cases hm : t ∈ B
    · rw [indicator_of_mem hm,section_mass r ht hm,exponentialPDF_of_nonneg ht,
        exponentialPDF_of_nonneg ht,← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity),mul_assoc,← Real.exp_add]
      congr 1
      rw [show -(a*t) + -((∑ j, (r j).1)*t) = -(R*t) by rw [← he];ring]
      field_simp
    · have h : Prod.mk t ⁻¹' beats J B = ∅ := by ext x; simp [beats,hm]
      simp [h,hm]
  · have hh := lt_of_not_ge ht
    simp [exponentialPDF_of_neg hh,Set.indicator]

theorem compare [Fintype J] (r : Rate J) {a R : ℝ} (ha : 0 < a)
    (hR : 0 < R) (he : (∑ j, (r j).1)+a=R) {B : Set ℝ} (hB : MeasurableSet B) :
    ((expMeasure a).prod (row r)) (beats J B) =
      ENNReal.ofReal (a/R) * expMeasure R B := by
  rw [Measure.prod_apply (beats_meas hB)]
  change (∫⁻ t, row r (Prod.mk t ⁻¹' beats J B) ∂volume.withDensity (exponentialPDF a)) =
    _ * (volume.withDensity (exponentialPDF R)) B
  rw [lintegral_withDensity_eq_lintegral_mul _ (f:=exponentialPDF a)
      (measurable_exponentialPDFReal a).ennreal_ofReal
      (measurable_measure_prodMk_left (ν:=row r) (beats_meas hB)),
    withDensity_apply _ hB,←lintegral_indicator hB,←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_congr (density r ha hR he B)

def win (A : Finset J) (i : J) :=
  {w : J → ℝ | ∀ j ∈ A, j ≠ i → w i < w j}

theorem win_meas (A : Finset J) (i : J) : MeasurableSet (win A i) := by
  have he : win A i = ⋂ j : A.erase i, {w : J → ℝ | w i < w j} := by
    ext x; simp [win];aesop
  rw [he]
  exact MeasurableSet.iInter (fun j => measurableSet_lt
    (measurable_pi_apply i) (measurable_pi_apply j.val))

def total (r : Rate J) (A : Finset J) := ∑ j ∈ A,(r j).1

theorem total_pos (r : Rate J) {A : Finset J} (hA : A.Nonempty) :
    0 < total r A := Finset.sum_pos (fun i _ => (r i).2) hA

/-- The strict winner and holding time have product law. In particular
the time has the exponential law at the sum of enabled rates. -/
theorem joint (r : Rate J) {A : Finset J} {i : J} (hi : i ∈ A)
    {B : Set ℝ} (hB : MeasurableSet B) :
    row r (win A i ∩ {w | w i ∈ B}) =
      ENNReal.ofReal ((r i).1 / total r A) * expMeasure (total r A) B := by
  let g : A.erase i → J := fun j => j.val
  have hs := split (clocks r) i g Subtype.val_injective
    (fun j => (Finset.mem_erase.mp j.property).1)
  have he : win A i ∩ {w | w i ∈ B} =
      (fun w : J → ℝ => (w i,fun j => w (g j))) ⁻¹' beats (A.erase i) B := by
    ext w
    simp [win,beats,g];aesop
  rw [he,row,hs.measure_preimage (beats_meas hB).nullMeasurableSet]
  apply compare (fun j => r (g j)) (r i).2 (total_pos r ⟨i,hi⟩) _ hB
  change (∑ j : A.erase i, (r j.val).1) + (r i).1 = total r A
  rw [Finset.univ_eq_attach, Finset.sum_attach (A.erase i) (fun j => (r j).1)]
  exact Finset.sum_erase_add _ _ hi

theorem winner (r : Rate J) {A : Finset J} {i : J} (hi : i ∈ A) :
    row r (win A i) = ENNReal.ofReal ((r i).1 / total r A) := by
  haveI := isProbabilityMeasure_expMeasure (total_pos r ⟨i,hi⟩)
  simpa using joint r hi MeasurableSet.univ

theorem disjoint (A : Finset J) : (A : Set J).PairwiseDisjoint (win A) := by
  intro i hi j hj hij
  exact Set.disjoint_left.mpr fun w h₁ h₂ =>
    (h₁ j hj (Ne.symm hij)).not_ge (h₂ i hi hij).le

theorem untied (r : Rate J) {A : Finset J} (hA : A.Nonempty) :
    row r (⋃ i ∈ A, win A i) = 1 := by
  have hp := total_pos r hA
  rw [measure_biUnion_finset (disjoint A) (fun i _ => win_meas A i)]
  refine (Finset.sum_congr rfl (fun i hi => winner r hi)).trans ?_
  rw [←ENNReal.ofReal_sum_of_nonneg (fun i _ => (div_pos (r i).2 hp).le),
    ←Finset.sum_div]
  exact (congrArg ENNReal.ofReal (div_self hp.ne')).trans ENNReal.ofReal_one

/-- Integral of any test which is constant on strict-winner cells.
The default behavior on ties does not appear. -/
theorem cells (r : Rate J) {A : Finset J} (hA : A.Nonempty)
    {f : (J → ℝ) → ℝ≥0∞} (g : J → ℝ≥0∞)
    (h : ∀ i ∈ A, ∀ w ∈ win A i, f w = g i) :
    (∫⁻ w, f w ∂row r) =
      ∑ i ∈ A, ENNReal.ofReal ((r i).1/total r A) * g i := by
  have hm : MeasurableSet (⋃ i ∈ A, win A i) :=
    MeasurableSet.biUnion (Finset.countable_toSet A) (fun i _ => win_meas A i)
  have he : ∀ᵐ w ∂row r, w ∈ ⋃ i ∈ A, win A i := by
    rw [ae_iff]
    change row r (⋃ i ∈ A, win A i)ᶜ = 0
    rw [measure_compl hm (measure_ne_top _ _),untied r hA,measure_univ,tsub_self]
  rw [←Measure.restrict_eq_self_of_ae_mem he,lintegral_biUnion_finset (disjoint A)
    (fun i _ => win_meas A i)]
  refine Finset.sum_congr rfl ?_
  intro i hi
  rw [setLIntegral_congr_fun (win_meas A i) (g:=fun _ => g i) (h i hi),
    setLIntegral_const,winner r hi,mul_comm]

abbrev Tape (J : Type*) := ℕ → J → ℝ
def draws (r : Rate J) := Measure.infinitePi (fun _ : ℕ => row r)
instance (r : Rate J) : IsProbabilityMeasure (draws r) := by
  unfold draws;infer_instance

def rest (w : Tape J) : Tape J := fun n => w (n+1)
theorem rest_meas : Measurable (rest (J:=J)) :=
  measurable_pi_lambda _ (fun n => measurable_pi_apply (n+1))

def join (z : (J → ℝ) × Tape J) : Tape J :=
  fun n => Nat.casesOn n z.1 z.2

theorem join_meas : Measurable (join (J:=J)) := by
  apply measurable_pi_lambda
  intro n
  cases n with
  | zero => exact measurable_fst
  | succ n => exact (measurable_pi_apply n).comp measurable_snd

/-- After comparison of the first row the whole untouched part of the tape
has its original law, independently of the first row. -/
theorem restart (r : Rate J) :
    MeasurePreserving (fun w : Tape J => (w 0,rest w)) (draws r) ((row r).prod (draws r)) :=
  split (fun _ : ℕ => row r) 0 Nat.succ Nat.succ_injective Nat.succ_ne_zero

theorem decompose (r : Rate J) {A : Finset J} (hA : A.Nonempty)
    {f : Tape J → ℝ≥0∞} (hf : Measurable f) (g : J → Tape J → ℝ≥0∞)
    (h : ∀ i ∈ A, ∀ w : Tape J, w 0 ∈ win A i → f w = g i (rest w)) :
    (∫⁻ w, f w ∂draws r) =
      ∑ i ∈ A, ENNReal.ofReal ((r i).1/total r A) * ∫⁻ w, g i w ∂draws r := by
  have he : (fun w : Tape J => (f ∘ join) (w 0,rest w)) = f := by
    funext w
    have H : join (w 0,rest w) = w := by funext n;cases n <;> rfl
    exact congrArg f H
  have hu := (restart r).lintegral_comp (hf.comp join_meas)
  rw [he,lintegral_prod _ (hf.comp join_meas).aemeasurable] at hu
  refine hu.trans (cells r hA (fun i => ∫⁻ w, g i w ∂draws r) ?_)
  intro i hi x hx
  exact lintegral_congr (fun w => h i hi (join (x,w)) hx)

end RenewableSelfRevision.Parent


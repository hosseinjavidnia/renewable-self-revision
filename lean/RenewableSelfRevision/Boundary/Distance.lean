import RenewableSelfRevision.Boundary.Density

/-! Fair binary value of measurable reports. Total variation equals the
greatest measurable event advantage and half the L1 density distance. -/
noncomputable section
namespace RenewableSelfRevision.Boundary.Distance
open MeasureTheory Set Filter
open scoped Classical

structure Choice (X : Type*) [MeasurableSpace X] where
  f : X → ℝ
  measurable : Measurable f
  range : ∀ x, f x ∈ Icc (0:ℝ) 1

variable {X : Type*} [MeasurableSpace X] (P Q : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (f : Choice X)

def sign (x : X) := (P.rnDeriv (P+Q) x).toReal - (Q.rnDeriv (P+Q) x).toReal
def yes := {x | 0 < sign P Q x}
def advantage := (∫ x, f.f x ∂P) - ∫ x, f.f x ∂Q
def tv := P.real (yes P Q) - Q.real (yes P Q)

omit [IsProbabilityMeasure P] [IsProbabilityMeasure Q] in
theorem test : MeasurableSet (yes P Q) :=
  measurableSet_lt measurable_const (((P.measurable_rnDeriv _).ennreal_toReal).sub
      (Q.measurable_rnDeriv _).ennreal_toReal)

def onSet {S : Set X} (h : MeasurableSet S) : Choice X where
  f := S.indicator 1
  measurable := measurable_one.indicator h
  range x := by by_cases hx : x ∈ S <;> simp [hx]

theorem integrable : Integrable f.f P := by
  apply Integrable.of_bound f.measurable.aestronglyMeasurable 1
  exact Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs,abs_of_nonneg (f.range x).1]
    exact (f.range x).2

theorem representation :
    Integrable (fun x => sign P Q x * f.f x) (P+Q) ∧
    (∫ x, sign P Q x * f.f x ∂(P+Q)) = advantage P Q f := by
  have hp : P ≪ P+Q := Measure.absolutelyContinuous_of_le (Measure.le_add_right le_rfl)
  have hq : Q ≪ P+Q := Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl)
  have hi := (integrable_rnDeriv_smul_iff hp).mpr (integrable P f)
  have hj := (integrable_rnDeriv_smul_iff hq).mpr (integrable Q f)
  simp only [sign,sub_smul,← smul_eq_mul]
  exact ⟨hi.sub hj, by rw [integral_sub hi hj,integral_rnDeriv_smul hp,integral_rnDeriv_smul hq]; rfl⟩

omit [IsProbabilityMeasure P] [IsProbabilityMeasure Q] in
theorem scored {S : Set X} (hs : MeasurableSet S) :
    advantage P Q (onSet hs) = P.real S - Q.real S := by
  simp only [advantage,onSet,integral_indicator_one hs]

def optimal := onSet (test P Q)

omit [IsProbabilityMeasure P] [IsProbabilityMeasure Q] in
theorem point (x : X) :
    sign P Q x * f.f x ≤ sign P Q x * (optimal P Q).f x := by
  by_cases h : 0 < sign P Q x
  · have hh : x ∈ yes P Q := h
    simpa only [optimal,onSet,Set.indicator_of_mem hh,Pi.one_apply] using
      mul_le_mul_of_nonneg_left (f.range x).2 h.le
  have hh : x ∉ yes P Q := h
  simp only [optimal,onSet,Set.indicator_of_notMem hh,mul_zero]
  exact mul_nonpos_of_nonpos_of_nonneg (not_lt.mp h) (f.range x).1

theorem upper : advantage P Q f ≤ tv P Q := by
  have hm := integral_mono (representation P Q f).1 (representation P Q (optimal P Q)).1
    (point P Q f)
  rwa [(representation P Q f).2,(representation P Q _).2,optimal,scored] at hm

theorem exact_event :
    IsGreatest {r | ∃ S : Set X, MeasurableSet S ∧ P.real S - Q.real S = r} (tv P Q) := by
  refine ⟨⟨yes P Q,test P Q,rfl⟩,?_⟩
  rintro _ ⟨S,hS,rfl⟩
  exact (scored P Q hS).symm.le.trans (upper P Q _)

theorem half :
    tv P Q = (∫ x, |sign P Q x| ∂(P+Q))/2 := by
  have h (x) : |sign P Q x| = 2 * (sign P Q x * (optimal P Q).f x) - sign P Q x := by
    by_cases h : 0 < sign P Q x
    · have hh : x ∈ yes P Q := h
      rw [abs_of_pos h]
      simp only [optimal,onSet,Set.indicator_of_mem hh,Pi.one_apply]
      ring
    have hh : x ∉ yes P Q := h
    rw [abs_of_nonpos (not_lt.mp h)]
    simp [optimal,onSet,hh]
  have hi := representation P Q (optimal P Q)
  have hg := representation P Q (onSet MeasurableSet.univ)
  rw [scored,measureReal_univ_eq_one,measureReal_univ_eq_one] at hg
  simp only [onSet,Set.indicator_univ,Pi.one_apply,mul_one,sub_self] at hg
  simp_rw [h]
  rw [integral_sub (hi.1.const_mul 2) hg.1,integral_const_mul,hi.2,hg.2,optimal,scored,tv]
  ring

theorem equality :
    advantage P Q f = tv P Q ↔
      ∀ᵐ x ∂(P+Q), sign P Q x ≠ 0 → f.f x = (optimal P Q).f x := by
  have ho := representation P Q (optimal P Q)
  have hf := representation P Q f
  let L (x) := sign P Q x * (optimal P Q).f x - sign P Q x * f.f x
  have hn : 0 ≤ L := fun x => sub_nonneg.mpr (point P Q f x)
  have hz := integral_eq_zero_iff_of_nonneg hn (ho.1.sub hf.1)
  unfold L at hz
  rw [integral_sub ho.1 hf.1,ho.2,hf.2,sub_eq_zero,eq_comm] at hz
  have he : advantage P Q (optimal P Q) = tv P Q := scored _ _ (test P Q)
  rw [he] at hz
  rw [hz]
  constructor
  · intro hm
    filter_upwards [hm] with x hx h
    exact (mul_left_cancel₀ h (sub_eq_zero.mp hx)).symm
  intro hm
  filter_upwards [hm] with x hx
  by_cases h : sign P Q x = 0
  · simp [h]
  simp [hx h]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

omit [IsProbabilityMeasure P] [IsProbabilityMeasure Q] in
theorem coupled {u v : Ω → X} (hu : Measurable u) (hv : Measurable v)
    (hp : μ.map u = P) (hq : μ.map v = Q) :
    tv P Q ≤ μ.real {x | u x ≠ v x} := by
  have he (w : Ω → X) (hw : Measurable w) :
      (μ.map w).real (yes P Q) = μ.real (w ⁻¹' yes P Q) := by
    rw [measureReal_def,Measure.map_apply hw (test P Q)]
    rfl
  have hi : u ⁻¹' yes P Q ⊆ v ⁻¹' yes P Q ∪ {x | u x ≠ v x} := by
    intro x hx
    by_cases h : u x = v x
    · exact .inl (show v x ∈ yes P Q from h ▸ (show u x ∈ yes P Q from hx))
    exact .inr h
  have h := (measureReal_mono (μ:=μ) hi).trans (measureReal_union_le _ _)
  rw [←he u hu,←he v hv,hp,hq] at h
  unfold tv
  linarith



def accuracy := ((∫ x, f.f x ∂P) + ∫ x, 1-f.f x ∂Q)/2
def reward (H L : ℝ) (g : Choice X) :=
  H * accuracy P Q g + L*(1-accuracy P Q g)

omit [IsProbabilityMeasure P] in
theorem formula (H L : ℝ) (g : Choice X) :
    reward P Q H L g = payoff H L (advantage P Q g) := by
  rw [reward,accuracy,integral_sub (integrable_const _) (integrable Q g),integral_const,
    measureReal_univ_eq_one,one_smul,advantage,payoff]
  ring

variable {H L : ℝ}

theorem restricted {D : Set (Choice X)} (hD : D.Nonempty) (h : L < H) :
    sSup (reward P Q H L '' D) = payoff H L (sSup (advantage P Q '' D)) := by
  have hb : BddAbove (advantage P Q '' D) := ⟨tv P Q,by
    rintro _ ⟨f,_,rfl⟩
    exact upper P Q f⟩
  have hu : ∀ r ∈ reward P Q H L '' D, r ≤ payoff H L (sSup (advantage P Q '' D)) := by
    rintro _ ⟨f,hf,rfl⟩
    rw [formula]
    exact (payoff_mono h).monotone (le_csSup hb ⟨f,hf,rfl⟩)
  apply le_antisymm (csSup_le (hD.image _) (fun _ hx => hu _ hx))
  let b := sSup (reward P Q H L '' D)
  have he : sSup (advantage P Q '' D) ≤ (b-L)*2/(H-L)-1 := by
    apply csSup_le (hD.image _)
    rintro _ ⟨f,hf,rfl⟩
    have hh : reward P Q H L f ≤ b := le_csSup ⟨_,hu⟩ ⟨f,hf,rfl⟩
    rw [formula,payoff] at hh
    rw [le_sub_iff_add_le,le_div_iff₀ (sub_pos.mpr h)]
    linarith
  rw [le_sub_iff_add_le,le_div_iff₀ (sub_pos.mpr h)] at he
  change payoff H L _ ≤ b
  unfold payoff
  linarith

end RenewableSelfRevision.Boundary.Distance

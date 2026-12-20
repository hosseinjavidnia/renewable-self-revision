import RenewableSelfRevision.Boundary.Report
import RenewableSelfRevision.Boundary.Kernel
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-! Measurable reporting space, finite common menu, integrable
conditional payoffs. The reference measure sums the report laws. -/
noncomputable section
namespace RenewableSelfRevision.Boundary
open MeasureTheory Finset
open scoped Classical

variable {A Y Z : Type*} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSpace Y]
    [Fintype Z] (D : Y → Menu A)

theorem measurable_choice (hd : ∀ a, MeasurableSet {y | a ∈ (D y).allowed})
    {s : Y → A → ℝ} (hs : ∀ a, Measurable (fun y => s y a)) :
    ∃ f : Y → A, Measurable f ∧ (∀ y, f y ∈ (D y).allowed) ∧
      ∀ y, s y (f y) = (D y).best (s y) := by
  let e := Fintype.equivFin A
  let enum (n : ℕ) := if h : n < Fintype.card A then e.symm ⟨n,h⟩ else Classical.arbitrary A
  have he (a : A) : enum (e a).val = a := by
    simp [enum,(e a).isLt]
  let win (y : Y) (n : ℕ) := enum n ∈ (D y).allowed ∧
    ∀ b, b ∈ (D y).allowed → s y b ≤ s y (enum n)
  have hm (n : ℕ) : MeasurableSet {y | win y n} := by
    simp only [win,Set.setOf_and,Set.setOf_forall]
    refine (hd _).inter (MeasurableSet.iInter fun b => ?_)
    convert (hd b).compl.union (measurableSet_le (hs b) (hs (enum n))) using 1
    ext y
    simp only [Set.mem_setOf,Set.mem_union,Set.mem_compl_iff]
    tauto
  let k := fun y => Nat.findGreatest (win y) (Fintype.card A)
  have hk (y : Y) : win y (k y) := by
    obtain ⟨a,ha,he'⟩ := (D y).attained (s y)
    apply Nat.findGreatest_spec (P:=win y) (e a).isLt.le
    simp only [win,he]
    exact ⟨ha,fun b hb => ((D y).available (s y) hb).trans_eq he'⟩
  exact ⟨fun y => enum (k y),(measurable_of_countable enum).comp
      (measurable_findGreatest (p:=win) (fun n _ => hm n)),
    fun y => (hk y).1,fun y => le_antisymm ((D y).available (s y) (hk y).1)
      ((D y).upper (hk y).2)⟩

namespace Report
variable (r : Z → ℝ) (M : Z → Measure Y) (W : Z → Y → A → ℝ)

def reference := ∑ z, M z
def density (z : Z) (y : Y) := ((M z).rnDeriv (reference M) y).toReal
def score := report r (density M) W
def value (f : Y → A) := ∑ z, r z * ∫ y, W z y (f y) ∂M z

theorem dominated (z : Z) : M z ≪ reference M := by
  apply Measure.absolutelyContinuous_of_le
  intro U
  rw [reference,Measure.finset_sum_apply]
  exact single_le_sum (f:=fun i => M i U) (fun _ _ => bot_le) (mem_univ z)

omit [Fintype A] [Nonempty A] [MeasurableSpace A] in
theorem measurable_score (hw : ∀ z a, Measurable (fun y => W z y a)) (a : A) :
    Measurable (fun y => score r M W y a) :=
  Finset.measurable_sum _ fun z _ => (measurable_const.mul
    ((M z).measurable_rnDeriv (reference M)).ennreal_toReal).mul (hw z a)

variable [∀ z, IsFiniteMeasure (M z)]

omit [Fintype A] [Nonempty A] [MeasurableSpace A] in
theorem representation (f : Y → A) (hi : ∀ z, Integrable (fun y => W z y (f y)) (M z)) :
    Integrable (fun y => score r M W y (f y)) (reference M) ∧
    (∫ y, score r M W y (f y) ∂reference M) = value r M W f := by
  haveI : IsFiniteMeasure (reference M) := by unfold reference; infer_instance
  let V (z : Z) (y : Y) := W z y (f y)
  let F (z : Z) (y : Y) := r z * (((M z).rnDeriv (reference M) y).toReal • V z y)
  have hf (z : Z) (_ : z ∈ univ) : Integrable (F z) (reference M) :=
    ((integrable_rnDeriv_smul_iff (dominated M z)).mpr (hi z)).const_mul _
  have he (y) : score r M W y (f y) = ∑ z, F z y := by
    simp only [score,report,density,F,V,smul_eq_mul,mul_assoc]
  simp_rw [he]
  refine ⟨integrable_finset_sum _ hf,?_⟩
  rw [integral_finset_sum _ hf]
  refine sum_congr rfl fun z _ => ?_
  unfold F
  rw [integral_const_mul,integral_rnDeriv_smul (dominated M z)]

theorem optimal (hd : ∀ a, MeasurableSet {y | a ∈ (D y).allowed})
    (hw : ∀ z a, Measurable (fun y => W z y a))
    (hi : ∀ f : Y → A, Measurable f → (∀ y, f y ∈ (D y).allowed) →
      ∀ z, Integrable (fun y => W z y (f y)) (M z)) :
    IsGreatest {v | ∃ f : Y → A, Measurable f ∧ (∀ y, f y ∈ (D y).allowed) ∧ value r M W f = v}
      (∫ y, (D y).best (score r M W y) ∂reference M) := by
  obtain ⟨f,hf,ha,he⟩ := measurable_choice D hd (measurable_score r M W hw)
  obtain ⟨hi',hv⟩ := representation r M W f (hi f hf ha)
  constructor
  · exact ⟨f,hf,ha,hv.symm.trans (integral_congr_ae (Filter.Eventually.of_forall he))⟩
  rintro _ ⟨g,hg,hb,rfl⟩
  obtain ⟨hg',hv'⟩ := representation r M W g (hi g hg hb)
  rw [←hv']
  refine (integral_mono hg' hi' ?_).trans_eq (integral_congr_ae (Filter.Eventually.of_forall he))
  intro y
  exact ((D y).available (score r M W y) (hb y)).trans_eq (he y).symm

end Report
end RenewableSelfRevision.Boundary

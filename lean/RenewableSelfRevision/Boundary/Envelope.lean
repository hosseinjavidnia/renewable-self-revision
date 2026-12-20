import RenewableSelfRevision.Boundary.General
import Mathlib.Tactic.Ring

/-! None means no live arrival. A bypass that can work is an ordinary
setting with its own last-rescuer envelope. -/
noncomputable section
namespace RenewableSelfRevision.Boundary
open MeasureTheory
open scoped Classical

structure Ceiling (A : Type*) where
  plus : A → ℝ
  minus : A → ℝ
  left : ∀ a, 0 ≤ plus a
  right : ∀ a, 0 ≤ minus a

def read {A : Type*} (f : A → ℝ) : Option A → ℝ
  | none => 0
  | some a => f a

def disagree {A : Type*} : Option A → Option A → Prop
  | some a, some b => a ≠ b
  | _, _ => False

namespace Ceiling
variable {A : Type*} (C : Ceiling A)

def charge (a b : Option A) := (read C.plus a + read C.minus b)/2

theorem charge_nn (a b : Option A) : 0 ≤ C.charge a b := by
  have ha : 0 ≤ read C.plus a := by cases a; exact le_rfl; exact C.left _
  have hb : 0 ≤ read C.minus b := by cases b; exact le_rfl; exact C.right _
  unfold charge
  positivity

variable [Fintype A] [Nonempty A]

def menu (A : Type*) [Fintype A] [Nonempty A] : Menu A :=
  ⟨Finset.univ,Finset.univ_nonempty⟩

def U := (menu A).best fun a => (C.plus a + C.minus a)/2
def V := ((menu A).best C.plus + (menu A).best C.minus)/2

theorem blind (a : A) : (C.plus a + C.minus a)/2 ≤ C.U :=
  (menu A).available (fun i => (C.plus i+C.minus i)/2) (Finset.mem_univ _)

theorem full (a b : A) : (C.plus a + C.minus b)/2 ≤ C.V :=
  div_le_div_of_nonneg_right (add_le_add
    ((menu A).available C.plus (Finset.mem_univ a))
    ((menu A).available C.minus (Finset.mem_univ b))) (by norm_num)

theorem nn : 0 ≤ C.U := by
  obtain ⟨a⟩ := ‹Nonempty A›
  exact (div_nonneg (add_nonneg (C.left _) (C.right _)) (by norm_num)).trans (C.blind a)

theorem ordered : C.U ≤ C.V := (menu A).upper fun a _ => C.full a a

theorem one_side (a : A) : C.plus a/2 ≤ C.U ∧ C.minus a/2 ≤ C.U := by
  constructor <;> linarith [C.left a,C.right a,C.blind a]

theorem same {a b : Option A} (h : ¬disagree a b) : C.charge a b ≤ C.U := by
  cases a <;> cases b
  · simpa [charge,read] using C.nn
  · simpa [charge,read] using (C.one_side _).2
  · simpa [charge,read] using (C.one_side _).1
  next a b =>
    have he : a=b := not_not.mp h
    subst b
    exact C.blind a

theorem any (a b : Option A) : C.charge a b ≤ C.V := by
  cases a <;> cases b
  · exact (C.same (by simp [disagree])).trans C.ordered
  · exact (C.same (by simp [disagree])).trans C.ordered
  · exact (C.same (by simp [disagree])).trans C.ordered
  exact C.full _ _

end Ceiling

variable {Ω A : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {E : Set Ω} {u v : Ω → ℝ} {a b : Ω → Option A} {δ : ℝ}

def splitEvent (a b : Ω → Option A) := {w | disagree (a w) (b w)}
def service (μ : Measure Ω) (u v : Ω → ℝ) := ((∫ w, u w ∂μ) + ∫ w, v w ∂μ)/2

namespace Ceiling
variable (C : Ceiling A)

def regular (E : Set Ω) (a b : Ω → Option A) :=
  Eᶜ.indicator (fun w => C.charge (a w) (b w))

theorem live (hu : Integrable u μ) (hv : Integrable v μ)
    (hu' : ∀ᵐ w ∂μ, u w ≤ 1) (hv' : ∀ᵐ w ∂μ, v w ≤ 1)
    (he : MeasurableSet E) (hd : μ.real E ≤ δ)
    (hi : Integrable (C.regular E a b) μ)
    (hp : ∀ᵐ w ∂μ, w ∉ E → u w ≤ read C.plus (a w) ∧ v w ≤ read C.minus (b w)) :
    service μ u v ≤ δ + ∫ w, C.regular E a b w ∂μ := by
  have hh : service μ u v ≤ μ.real E + ∫ w, C.regular E a b w ∂μ := by
    have hc : Integrable (E.indicator (fun _ => (1:ℝ))) μ := (integrable_const _).indicator he
    have h1 : (∫ w, E.indicator (fun _ => (1:ℝ)) w ∂μ) = μ.real E := by
      rw [integral_indicator he,setIntegral_const,smul_eq_mul,mul_one]
    rw [service,←integral_add hu hv,←integral_div,←h1,←integral_add hc hi]
    refine integral_mono_ae ((hu.add hv).div_const _) (hc.add hi) ?_
    filter_upwards [hu',hv',hp] with w h1 h2 h3
    by_cases hw : w ∈ E
    · simp [regular,Set.indicator,hw]
      linarith
    simp [regular,Set.indicator,hw,charge]
    linarith [(h3 hw).1,(h3 hw).2]
  exact hh.trans (add_le_add_right hd _)

variable [Fintype A] [Nonempty A]

theorem response (hi : Integrable (C.regular E a b) μ) (hm : MeasurableSet (splitEvent a b)) :
    (∫ w, C.regular E a b w ∂μ) ≤ C.U + (C.V-C.U)*μ.real (splitEvent a b) := by
  let D := splitEvent a b
  have hc : Integrable (D.indicator (fun _ => C.V-C.U)) μ := (integrable_const _).indicator hm
  have hh : ∫ w, C.regular E a b w ∂μ ≤ ∫ w, C.U + D.indicator (fun _ => C.V-C.U) w ∂μ := by
    refine integral_mono hi ((integrable_const _).add hc) ?_
    intro w
    have ht : C.regular E a b w ≤ C.charge (a w) (b w) := by
      unfold regular Set.indicator
      split
      · exact le_rfl
      exact C.charge_nn _ _
    apply ht.trans
    by_cases hw : w ∈ D
    · simp only [Set.indicator_of_mem hw,add_sub_cancel]
      linarith [C.any (a w) (b w)]
    simp only [Set.indicator_of_notMem hw,add_zero]
    exact C.same hw
  rw [integral_add (integrable_const _) hc,integral_const,measureReal_univ_eq_one,one_smul,
    integral_indicator hm,setIntegral_const,smul_eq_mul,mul_comm (μ.real _)] at hh
  exact hh

end Ceiling

end RenewableSelfRevision.Boundary

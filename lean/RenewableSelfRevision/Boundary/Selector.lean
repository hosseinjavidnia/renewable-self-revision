import RenewableSelfRevision.Boundary.Variation
import Mathlib.Tactic.FieldSimp

noncomputable section
namespace RenewableSelfRevision.Boundary

structure Rule (X : Type*) where
  positive : X → ℝ
  valid : ∀ i, positive i ∈ Set.Icc (0:ℝ) 1

def payoff (H L d : ℝ) := L+(H-L)*(1+d)/2

theorem payoff_mono {H L : ℝ} (h : L < H) : StrictMono (payoff H L) := by
  intro x y he
  unfold payoff
  linarith [mul_lt_mul_of_pos_left he (sub_pos.mpr h)]

theorem trial_test {H L Δ d s : ℝ} (hp : 0 < payoff H L d) :
    payoff H L Δ < s * payoff H L d ↔ payoff H L Δ / payoff H L d < s :=
  (div_lt_iff₀ hp).symm

namespace Mass
open Finset
open scoped Classical

variable {X : Type*} [Fintype X] (P Q : Mass X) {H L : ℝ}

def diff (f : Rule X) := ∑ i, f.positive i * (P.p i - Q.p i)
def accuracy (f : Rule X) :=
  (∑ i, (P.p i * f.positive i + Q.p i * (1-f.positive i)))/2
def reward (H L : ℝ) (f : Rule X) := H * P.accuracy Q f + L*(1-P.accuracy Q f)
def optimal : Rule X where
  positive i := if Q.p i < P.p i then 1 else 0
  valid _ := by split <;> simp
def discrimination (D : Set (Rule X)) := sSup (P.diff Q '' D)

theorem identity (f : Rule X) : P.accuracy Q f = (1 + P.diff Q f)/2 := by
  have he (i : X) : P.p i * f.positive i + Q.p i * (1-f.positive i) =
      Q.p i + f.positive i*(P.p i-Q.p i) := by ring
  simp only [accuracy,he,sum_add_distrib,Q.total,diff]

theorem formula (H L : ℝ) (f : Rule X) : P.reward Q H L f = payoff H L (P.diff Q f) := by
  rw [reward,identity,payoff]
  ring

theorem local_advantage (f : Rule X) (i : X) :
    f.positive i * (P.p i-Q.p i) ≤ P.residual Q i := by
  unfold residual common
  rcases le_total (P.p i) (Q.p i) with h|h
  · rw [min_eq_left h,sub_self]
    exact mul_nonpos_of_nonneg_of_nonpos (f.valid i).1 (sub_nonpos.mpr h)
  rw [min_eq_right h]
  exact mul_le_of_le_one_left (sub_nonneg.mpr h) (f.valid i).2

theorem diff_le (f : Rule X) : P.diff Q f ≤ P.tv Q :=
  sum_le_sum fun i _ => P.local_advantage Q f i

theorem oracle : P.diff Q (P.optimal Q) = P.tv Q := by
  refine sum_congr rfl fun i _ => ?_
  unfold optimal residual common
  dsimp only
  split
  next h => rw [min_eq_right h.le,one_mul]
  next h => rw [min_eq_left (not_lt.mp h),sub_self,zero_mul]

theorem best_iff (f : Rule X) :
    P.diff Q f = P.tv Q ↔
      (∀ i, Q.p i < P.p i → f.positive i = 1) ∧
      (∀ i, P.p i < Q.p i → f.positive i = 0) := by
  have he := sum_eq_sum_iff_of_le (s:=univ) (fun i _ => P.local_advantage Q f i)
  rw [diff,tv,he]
  constructor
  · intro hm
    constructor
    · intro i hi
      have hh := hm i (mem_univ i)
      rw [residual,common,min_eq_right hi.le] at hh
      exact mul_right_cancel₀ (sub_pos.mpr hi).ne' (hh.trans (one_mul _).symm)
    intro i hi
    have hh := hm i (mem_univ i)
    rw [residual,common,min_eq_left hi.le,sub_self] at hh
    exact (mul_eq_zero.mp hh).resolve_right (sub_neg.mpr hi).ne
  rintro ⟨hl,hr⟩ i _
  unfold residual common
  rcases lt_trichotomy (P.p i) (Q.p i) with hi|hi|hi
  · rw [hr i hi,min_eq_left hi.le,sub_self,zero_mul]
  · simp [hi]
  rw [hl i hi,min_eq_right hi.le,one_mul]

theorem restricted {D : Set (Rule X)} (hD : D.Nonempty) (h : L < H) :
    sSup (P.reward Q H L '' D) = payoff H L (P.discrimination Q D) := by
  have hb : BddAbove (P.diff Q '' D) := ⟨P.tv Q,by
    rintro _ ⟨f,_,rfl⟩
    exact P.diff_le Q f⟩
  have hu : ∀ r ∈ P.reward Q H L '' D, r ≤ payoff H L (P.discrimination Q D) := by
    rintro _ ⟨f,hf,rfl⟩
    rw [formula]
    exact (payoff_mono h).monotone (le_csSup hb ⟨f,hf,rfl⟩)
  apply le_antisymm (csSup_le (hD.image _) (fun _ hx => hu _ hx))
  let b := sSup (P.reward Q H L '' D)
  have he : P.discrimination Q D ≤ (b-L)*2/(H-L)-1 := by
    apply csSup_le (hD.image _)
    rintro _ ⟨f,hf,rfl⟩
    have hh : P.reward Q H L f ≤ b := le_csSup ⟨_,hu⟩ ⟨f,hf,rfl⟩
    rw [formula,payoff] at hh
    rw [le_sub_iff_add_le,le_div_iff₀ (sub_pos.mpr h)]
    linarith
  rw [le_sub_iff_add_le,le_div_iff₀ (sub_pos.mpr h)] at he
  change payoff H L _ ≤ b
  unfold payoff
  linarith

theorem excluded {Δ : ℝ} (h : L < H) (hΔ : P.tv Q ≤ Δ) (f : Rule X) :
    P.reward Q H L f ≤ payoff H L Δ := by
  rw [formula]
  exact (payoff_mono h).monotone ((P.diff_le Q f).trans hΔ)

theorem attainable {D : Set (Rule X)} (h : L < H) (hf : P.optimal Q ∈ D) :
    IsGreatest (P.reward Q H L '' D) (payoff H L (P.tv Q)) := by
  refine ⟨⟨_,hf,by rw [formula,oracle]⟩,?_⟩
  rintro _ ⟨f,_,rfl⟩
  exact P.excluded Q h le_rfl f

theorem blind (f : Rule X) (hc : ∀ i j, f.positive i = f.positive j) :
    P.diff Q f = 0 := by
  obtain ⟨i⟩ : Nonempty X := by
    by_contra! h
    have he := P.total
    simp at he
  have he := fun j => hc j i
  simp only [diff,he,←mul_sum,sum_sub_distrib,P.total,Q.total,sub_self,mul_zero]

end Mass
end RenewableSelfRevision.Boundary

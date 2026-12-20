import RenewableSelfRevision.Supply.Typed
import RenewableSelfRevision.Ensemble.Policies

open Real Set Matrix Finset Filter Topology
open RenewableSelfRevision.Supply RenewableSelfRevision.Sparse
noncomputable section
namespace RenewableSelfRevision.Ensemble

/-- K is the finite operative or verified return. J is a submatrix of
actual marked returns. ν is the entry row before the first dry age. -/
structure Machine (S : Type*) [Fintype S] (b u q l D : ℝ) where
  K : Matrix S S ℝ
  J : Matrix S S ℝ
  ν : S → ℝ
  start : ∃ i, 0 < ν i
  init : 0 ≤ ν
  nn : NN K
  marked : NN J
  sub : NN (K-J)
  row : ∀ i, l ≤ (K *ᵥ 1) i ∧ (K *ᵥ 1) i ≤ D
  turns : ∀ i, l/2 ≤ (J *ᵥ 1) i
  hb : 0 < b
  hu : u ∈ Set.Ioo (0:ℝ) 1
  hq : q ∈ Set.Ioo (0:ℝ) 1
  hl : b < l
  hD : D < 1

namespace Machine
variable {S : Type*} [Fintype S] [DecidableEq S] {b u q l D : ℝ} (M : Machine S b u q l D)

omit [DecidableEq S] in
theorem rates : l ≤ peak M.K M.ν ∧ peak M.K M.ν ≤ D := by
  obtain ⟨i,hi⟩ := M.start
  have he := (M.hb.trans M.hl).trans_le ((M.row i).1.trans (M.row i).2)
  exact ⟨Supply.lower M.nn (w:=1) ⟨i,⟨i,hi,.refl⟩,one_pos⟩
      (fun j _ => by simpa using (M.row j).1),
    Supply.upper M.nn (v:=1) (fun _ => one_pos) he.le
      (fun j _ => by simpa using (M.row j).2)⟩

omit [DecidableEq S] in
theorem marking (hl : 2/3 < l) (i : S) :
    ((M.K-M.J) *ᵥ 1) i < peak M.K M.ν := by
  rw [sub_mulVec,Pi.sub_apply]
  linarith [M.hD,M.rates.1,(M.row i).2,M.turns i]

def event (x y : Bool × S) := if x.1 ∧ y.1 then u*q*M.J x.2 y.2 else 0
def trial : Marked (Bool × S) (Bool × (Bool × S)) where
  p x a := if a.1 then M.event x a.2 else slots M.K b u q x a.2 - M.event x a.2
  next _ a := a.2
  mark _ a := a.1.toNat
  nn x a := by
    rcases a with ⟨e,y⟩
    cases e
    · simpa [slotPrice,event] using
        slotPrice_nn M.nn M.marked M.sub M.hb.le (Ioo_subset_Icc_self M.hu)
          (Ioo_subset_Icc_self M.hq) (z:=0) le_rfl x y
    simp only [if_true,event]
    split
    · exact mul_nonneg (mul_nonneg M.hu.1.le M.hq.1.le) (M.marked _ _)
    exact le_rfl

theorem priced (z : ℝ) : M.trial.projects id z (slotPrice M.K M.J b u q z) := by
  intro i f
  simp only [trial,Fintype.sum_prod_type,Fintype.sum_bool,id_eq,mulVec,dotProduct,
    ←sum_add_distrib,slotPrice,of_apply,event]
  apply sum_congr rfl
  intro j _
  simp only [Bool.toNat_true,Bool.toNat_false,pow_zero,pow_one,if_true,Bool.false_eq_true,if_false,and_false]
  split <;> ring

theorem ordinary : M.trial.projects id 1 (slots M.K b u q) := by
  have h : slotPrice M.K M.J b u q 1 = slots M.K b u q := by ext; simp [slotPrice]
  rw [←h]
  exact M.priced 1

omit [DecidableEq S] in
theorem commissioned : Marks.entry (atFull M.ν) id M.ν := by
  refine ⟨?_,?_,fun _ => rfl⟩
  · intro j
    rw [atFull]
    split
    · exact M.init _
    exact le_rfl
  rintro ⟨h,i⟩
  cases h <;> simp [atFull]

def rate := one_factor b u (peak M.K M.ν) q
def degree := exponent M.K M.ν
def returns (n : ℕ) := survival (slots M.K b u q) (atFull M.ν) n
def enough (n m : ℕ) := atFull M.ν ⬝ᵥ Marks.enough M.trial id n m

theorem paid : powerBounds M.returns M.rate M.degree := by
  have he := M.hl.trans_le M.rates.1
  have h := served_power M.hb M.hu M.hq he (powered_order M.nn M.init (M.hb.trans he))
    (M:=1) one_pos (h:=1) le_rfl
  rw [one_factor_eq M.hb M.hu M.hq he] at h
  have hw : M.returns = served b u q (survival M.K M.ν) 1 1 := funext fun _ => slot_full_mass ..
  rw [hw]
  exact h

theorem frequency (hl : 2/3 < l) :
    ∃ m : ℕ, 0 < m ∧ comparable (fun n => M.enough n (n/m)) (comparisonTerm M.degree M.rate) := by
  obtain ⟨m,_,_,hm,_,_,_,_,h⟩ := Marks.typed M.trial M.nn M.marked M.sub M.hb M.hu M.hq
    (z:=1/2) (by norm_num) M.init (M.hl.trans_le M.rates.1) (M.marking hl)
    M.ordinary (M.priced _) M.commissioned
  exact ⟨m,hm,h⟩

end Machine
end RenewableSelfRevision.Ensemble

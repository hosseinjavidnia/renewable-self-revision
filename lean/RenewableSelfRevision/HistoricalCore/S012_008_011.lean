import RenewableSelfRevision.HistoricalCore.S012_007_010
import RenewableSelfRevision.HistoricalCore.S012_001_004

/-! S12.8 and .11. Consumable stock and a common two-route device. -/
noncomputable section
namespace RenewableSelfRevision.HistoricalCore
open Set

namespace Test
variable {S A Z : Type*} {D : Test S A} {C : Set S} {x y : S} {w : List A}

theorem paidCount (stock : S → ℝ) (cost : A → ℕ) {r : ℝ}
    (hstep : ∀ i a j, D.step i a j → stock j + cost a * r ≤ stock i)
    (h : D.Walk C x w y) : stock y + (w.map cost).sum * r ≤ stock x := by
  induction h with
  | nil => simp
  | cons _ _ hs _ ih =>
    rw [List.map_cons,List.sum_cons,Nat.cast_add,add_mul]
    linarith [hstep _ _ _ hs]

theorem Scope.consumable (G : D.Scope Z) (stock : S → ℝ) (cost : A → ℕ) {r : ℝ}
    (hr : 0 < r) (hn : ∀ i ∈ D.eligible, 0 ≤ stock i)
    (hstep : ∀ i a j, D.step i a j → stock j + cost a * r ≤ stock i)
    (hword : ∀ m : ℕ, ∃ z w, G.Word (G.tag x) w z ∧ m ≤ (w.map cost).sum) :
    ¬∃ C, x ∈ C ∧ D.feasible C := by
  rintro ⟨C,hx,hc⟩
  obtain ⟨m,hm⟩ := exists_nat_gt (stock x / r)
  obtain ⟨z,w,hw,hnw⟩ := hword m
  obtain ⟨y,hy,_,h⟩ := G.follows hc hx hw
  rw [div_lt_iff₀ hr] at hm
  have hcst := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr hnw) hr.le
  linarith [hn y (hc hy).1,paidCount stock cost hstep h]

end Test

namespace Panels

/-- State is the installed mode and an intact switch flag.
The diagnostic repair uses the current fuel and leaves the mode fixed.
An external source in the third regime can activate neither route. -/
abbrev Panel := Bool × Bool

inductive Request
  | repair
  | flip
  | third
  deriving DecidableEq

def machine (lossless wide : Bool) : Test Panel Request where
  eligible := {x | x.2 = true}
  ask x a := a ≠ .third ∨ (wide = true ∧ x.1 = false)
  step x a y :=
    match a with
    | .repair => y = x
    | .flip => x.2 = true ∧ y = (!x.1, lossless)
    | .third => False

def change (lossless : Bool) : (machine lossless false).Scope Bool where
  tag := Prod.fst
  edge z a z' := a = .flip ∧ z' = !z
  request := by rintro x _ _ _ ⟨rfl,_⟩; exact .inl (by decide)
  result := by rintro x _ _ _ _ ⟨rfl,rfl⟩ ⟨_,rfl⟩; rfl

theorem words (lossless z : Bool) (n : ℕ) :
    ∃ r, (change lossless).Word z (List.replicate n Request.flip) r := by
  induction n generalizing z with
  | zero => exact ⟨_,.nil⟩
  | succ n ih =>
    obtain ⟨r,h⟩ := ih (!z)
    rw [List.replicate_succ]
    exact ⟨r,.cons ⟨rfl,rfl⟩ h⟩

theorem reachable (lossless : Bool) :
    (change lossless).reaches (false,true) := by
  rintro (_|_)
  · exact ⟨[],.nil⟩
  · exact ⟨[.flip],.cons ⟨rfl,rfl⟩ .nil⟩

def toll : Request → ℕ
  | .flip => 1
  | _ => 0

def left (x : Panel) := if x.2 then (1:ℝ) else 0

theorem oneOnly :
    (machine false false).step (false,true) .flip (true,false) ∧
    (false,true) ∉ (machine false false).core := by
  refine ⟨⟨rfl,rfl⟩,fun h => ?_⟩
  refine (change false).consumable left toll (r:=1) zero_lt_one ?_ ?_ ?_
    ((machine false false).greatest.mp h)
  · intro i _
    unfold left
    split <;> norm_num
  · intro i a j hj
    cases a with
    | repair =>
      change j = i at hj
      simp [hj,toll]
    | flip =>
      change i.2 = true ∧ j = (!i.1,false) at hj
      simp [hj.1,hj.2,toll,left]
    | third => exact False.elim hj
  intro m
  obtain ⟨z,hz⟩ := words false false m
  refine ⟨z,_,hz,?_⟩
  simp [List.map_replicate,toll]

theorem indefinitely : (machine true false).feasible (machine true false).eligible := by
  intro x hx
  refine ⟨hx,fun a ha => ?_⟩
  cases a with
  | repair => exact ⟨_,hx,rfl⟩
  | flip => exact ⟨(!x.1,true),rfl,hx,rfl⟩
  | third => simp [machine] at ha

theorem scope :
    (false,true) ∈ (machine true false).core ∧ (false,true) ∉ (machine true true).core := by
  refine ⟨(machine true false).greatest.mpr ⟨(machine true false).eligible,rfl,indefinitely⟩,fun h => ?_⟩
  obtain ⟨_,_,hf⟩ := ((machine true true).works h).2 .third (.inr ⟨rfl,rfl⟩)
  exact hf

/-- Paid prefix of each authorized operation. An incoming unit is
harvested before the debit. Repair and switch are distinct. -/
def charge (a : Request) : Account :=
  ⟨0,1,0,0,(if a = .repair then 1 else 0),0,(if a = .flip then 1 else 0),
    0,0,0,0⟩

theorem accounting (a : Request) (ha : a ≠ .third) :
    (charge a).balance ∧ (charge a).remaining = 0 ∧
    (charge a).repair + (charge a).revision = 1 := by
  cases a <;> norm_num [charge,Account.balance,Account.other] at * <;> decide

theorem retained {x y : Panel} {a : Request} (h : (machine true false).step x a y) :
    left y = left x := by
  cases a with
  | repair => exact congrArg left h
  | flip =>
    change x.2 = true ∧ y = (!x.1,true) at h
    simp [left,h.1,h.2]
  | third => exact False.elim h

end Panels
end RenewableSelfRevision.HistoricalCore

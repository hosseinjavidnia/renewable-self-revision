import RenewableSelfRevision.GraphAudit.Use
noncomputable section
namespace RenewableSelfRevision.GraphAudit
open Finset HistoricalFormation
open scoped Classical
variable {S : Type} [Fintype S] {R : S → S → Prop} {s r : S} {k : Rates} {E : ℕ}

namespace Use
variable (d : Law S)
def whole (z : Bool) (x : ℕ) : UnitState S := ⟨univ,z,x⟩
def beginAt (z : Bool) := whole (S:=S) z d.cap

variable {d} {z : Bool} {a b : UnitState S} {j : Op S} {l : List (Op S)}
theorem append {c : UnitState S} {l' : List (Op S)} (h : Trace d z a l b)
    (ht : Trace d z b l' c) : Trace d z a (l++l') c := by
  induction h with
  | empty => exact ht
  | more hx e _ ih => exact .more hx e (ih ht)

omit [Fintype S] in
theorem tally_add (f : Op S → ℕ) (u v : List (Op S)) :
    tally f (u++v) = tally f u + tally f v := by simp [tally]

theorem grow {n x : ℕ} (d : Law S) (hx : 0 < x) (h : x+n ≤ d.cap) (z : Bool) :
    Trace d z (whole z x) (List.replicate n .credit) (whole z (x+n)) := by
  haveI : Nonempty S := ⟨d.key⟩
  induction n generalizing x with
  | zero => exact .empty ⟨hx,univ_nonempty⟩
  | succ n ih =>
    rw [List.replicate_succ,show x+(n+1)= x+1+n by omega]
    exact .more ⟨hx,univ_nonempty⟩ ⟨rfl,mem_univ _,show x < d.cap by omega⟩
      (ih (x:=x+1) (by omega) (by omega))

def round : ℕ → List (Op S)
  | 0 => []
  | n+1 => .credit :: .serve :: round n

theorem rounds (d : Law S) {x : ℕ} (hx : 0 < x) (hu : x < d.cap) (n : ℕ) :
    Trace d true (whole true x) (round n) (whole true x) ∧
    tally jobs (round (S:=S) n) = n ∧ tally changes (round (S:=S) n) = 0 := by
  haveI : Nonempty S := ⟨d.key⟩
  induction n with
  | zero => exact ⟨.empty ⟨hx,univ_nonempty⟩,rfl,rfl⟩
  | succ n ih =>
    refine ⟨.more ⟨hx,univ_nonempty⟩ ⟨rfl,mem_univ _,hu⟩
      (.more ⟨Nat.succ_pos _,univ_nonempty⟩ ⟨rfl,Nat.succ_pos _⟩ ih.1),?_⟩
    change 0+(1+tally jobs (round (S:=S) n)) = _ ∧ 0+(0+tally changes (round (S:=S) n)) = _
    rw [ih.2.1,ih.2.2]; omega

theorem replace (hd : d.key ≠ d.inlet) (h : repair d.g d.key) (z : Bool) :
    ∃ i, Trace d z (beginAt d (!z)) [.turn,.mend i d.key] (whole z (d.cap-d.cost)) := by
  haveI : Nonempty S := ⟨d.key⟩
  obtain ⟨i,hi,he⟩ := h
  have hu : 0 < d.cap-d.cost := Nat.sub_pos_of_lt d.fits
  have hx : (univ.erase d.key).Nonempty := ⟨d.inlet,by simp [Ne.symm hd]⟩
  refine ⟨i,.more ⟨lt_trans d.paid d.fits,univ_nonempty⟩
    ⟨show z ≠ (!z) by cases z <;> decide,rfl,rfl⟩ ?_⟩
  refine .more ⟨hu,hx⟩ ⟨(Bool.not_not z).symm,hi,notMem_erase _ _,he⟩ ?_
  simp only [next,beginAt,whole,Bool.not_not,insert_erase (mem_univ _)]
  exact .empty ⟨hu,univ_nonempty⟩

theorem through (hd : d.key ≠ d.inlet) (h : repair d.g d.key) (N : ℕ) :
    ∃ u, Trace d true (beginAt d false) u (whole true (d.cap-d.cost)) ∧
      tally jobs u = N ∧ tally changes u = 1 := by
  obtain ⟨i,he⟩ := replace hd h true
  obtain ⟨hc,hm,hw⟩ := rounds d (Nat.sub_pos_of_lt d.fits)
    (Nat.sub_lt (d.paid.trans d.fits) d.paid) N
  refine ⟨_,append he hc,?_⟩
  rw [tally_add,tally_add,hm,hw]
  exact ⟨Nat.zero_add _,rfl⟩

theorem rearm (hd : d.key ≠ d.inlet) (h : repair d.g d.key) (z : Bool) :
    ∃ u, Trace d z (beginAt d (!z)) u (beginAt d z) ∧
      tally changes u = 1 ∧ u.length = 2+d.cost ∧
      ¬accepts d z (beginAt d z) .turn ∧ accepts d (!z) (beginAt d z) .turn := by
  obtain ⟨i,he⟩ := replace hd h z
  have hu := Nat.sub_add_cancel d.fits.le
  have ht := grow d (Nat.sub_pos_of_lt d.fits) hu.le z
  rw [hu] at ht
  refine ⟨_,append he ht,?_,?_,?_,?_⟩
  · simp [tally,changes]
  · simp; omega
  · simp [accepts,beginAt,whole]
  · exact ⟨show (!z) ≠ z by cases z <;> decide,rfl,rfl⟩
end Use

end RenewableSelfRevision.GraphAudit

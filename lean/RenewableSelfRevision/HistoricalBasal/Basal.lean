import RenewableSelfRevision.HistoricalBasal.Episode
import RenewableSelfRevision.HistoricalCore.S012_019
import RenewableSelfRevision.HistoricalCore.S012_019Identity
import RenewableSelfRevision.HistoricalBasal.Exposure

namespace RenewableSelfRevision.HistoricalBasal.Basal
open Real HistoricalCore

/-- At each newly assessed event, the rooted predecessor test may
certify continuation, exclude it, or leave it unresolved. -/
structure Record where
  established : Bool
  separate : Bool
  founds : Bool
  predecessor : Option Bool

def birth (r : Record) :=
  r.established && r.separate && r.founds && decide (r.predecessor = some false)

theorem certifies (r : Record) :
    birth r ↔ r.established ∧ r.separate ∧ r.founds ∧ r.predecessor=some false := by
  simp [birth,and_assoc]

theorem sameActive :
    birth ⟨true,true,true,some false⟩ ∧
    ¬birth ⟨true,true,true,some true⟩ ∧ ¬birth ⟨true,true,true,none⟩ := by decide

variable {X : Type*}
def first (p : X → Bool) : List X → Option X
  | [] => none
  | h::t => if p h then some h else first p t

theorem earliest (p : X → Bool) (x : X) (w : List X) :
    first p w = some x ↔ p x ∧ ∃ u v,w=u++(x::v) ∧ ∀ z ∈ u,¬p z := by
  induction w with
  | nil => simp [first]
  | cons h t ih =>
    rw [first]
    constructor
    · split
      · intro he
        cases he
        exact ⟨by assumption,[],t,rfl,by simp⟩
      rename_i hn
      intro he
      obtain ⟨hp,u,v,rfl,hu⟩ := ih.mp he
      exact ⟨hp,h::u,v,rfl,by simpa using And.intro hn hu⟩
    rintro ⟨hp,_|⟨a,u⟩,v,he,hu⟩
    · simp only [List.nil_append,List.cons.injEq] at he
      rw [he.1,if_pos hp]
    simp only [List.cons_append,List.cons.injEq] at he
    rw [he.1,if_neg (hu a (by simp))]
    exact ih.mpr ⟨hp,u,v,he.2,fun z hz => hu z (by simp [hz])⟩

/-- Worn and fresh sites have the same registered operative setting.
Maintenance spends one packet and is enabled once per worn site.
The action n is true for replacement at the b site. -/
structure Worn where
  b : Bool
  c : Bool
  bank : ℕ

def active : Worn := ⟨true,true,2⟩
def enabled (s : Worn) (n : Bool) : Bool := decide (0 < s.bank) && if n then s.b else s.c
def put (s : Worn) (n : Bool) : Worn :=
  ⟨s.b && !n,s.c && n,s.bank-1⟩

theorem two_packets (n : Bool) :
    enabled active n ∧ enabled (put active n) (!n) ∧
    (put (put active n) (!n)).bank=0 ∧
    ¬(∃ i,enabled (put (put active n) (!n)) i) := by
  cases n <;> simp [active,enabled,put]

/-- Role b, channel c, role c, channel b are successive vertices. -/
def circuit (i j : Fin 4) : Bool := decide (j.val=(i.val+1)%4)
theorem exchange :
    feedback circuit (fun i => decide (i=0)) (fun i => decide (i=1))
      (fun i => decide (∀ j, route circuit i j ∧ route circuit j i)) := by
  decide

noncomputable def gap :=
  (1-exp (-(1/2)))^2 * exp (-0.03) * (exp (-0.005)-exp (-0.01))
theorem positive : 0 < gap := by
  have hh : 0 < exp (-0.005)-exp (-0.01) := sub_pos.mpr (exp_lt_exp.mpr (by norm_num))
  have hk : 0 < 1-exp (-(1/2)) := sub_pos.mpr (exp_lt_one_iff.mpr (by norm_num))
  unfold gap
  positivity

theorem tolerance : 0.9 < exp (-0.04) ∧ 0.1 < exp (-0.04)*(1-exp (-4)) := by
  have he : 0.9 < exp (-0.04) := by linarith [add_one_le_exp (-0.04)]
  have hw : exp (-4) ≤ 1/5 := by
    rw [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]; linarith [add_one_le_exp 4]
  exact ⟨he,by nlinarith⟩

end RenewableSelfRevision.HistoricalBasal.Basal

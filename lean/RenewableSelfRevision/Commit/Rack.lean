import RenewableSelfRevision.Commit.Paid
noncomputable section
namespace RenewableSelfRevision.Commit
open Filter Set Topology RenewableSelfRevision.Learning
open scoped RealInnerProductSpace

open RenewableSelfRevision.Chamber
namespace Line


def reserve (m : ℕ) (x : Z) := {x with occupied := x.occupied + m}
def liftStep (m : ℕ) (s : S) : S := ⟨reserve m s.src,s.c,s.e⟩
variable {x y : Z} {s : S} {w : List S}

theorem output (m : ℕ) (s : S) :
    out feeTable (liftStep m s) = reserve m (out feeTable s) := by
  rcases s with ⟨x,c,e⟩
  rcases e with u|_
  · cases u <;>simp [reserve,out,liftStep,edit,react,slots]
  simp [reserve,out,liftStep,edit,slots,feeTable]

theorem seats (m : ℕ) (h : Bounded (cap 0) x) : Bounded (cap m) (reserve m x) := by
  have hh : x.occupied = 0 := by
    have := h.2.2.2
    simp only [cap] at this
    omega
  exact ⟨h.1,h.2.1,h.2.2.1,by simp [cap,reserve,hh]⟩

theorem jump (m : ℕ) (h : Enabled (cap 0) feeTable s) :
    Enabled (cap m) feeTable (liftStep m s) := by
  refine ⟨seats _ h.initial,h.live,h.token,?_,h.funded,by rw [output];exact seats _ h.fit⟩
  have h' := h.enabledFrom
  rcases s with ⟨x,c,e⟩
  rcases e with u|_
  · cases u <;>exact h'
  exact h'

theorem bank (m : ℕ) (h : Steps (cap 0) feeTable x w y) :
    Steps (cap m) feeTable (reserve m x) (w.map (liftStep m)) (reserve m y) := by
  induction h with
  | nil => exact .nil _
  | cons ok _ ih => exact .cons (jump m ok) (by rw [output];exact ih)

def refresh (c : Bool) := [charge c 0,(c,.reaction .readout)] ++ supply c 3
def refresher (c : Bool) := expand (startCell c) (refresh c)

theorem one (c : Bool) :
    Steps (cap 0) feeTable (startCell c) (refresher c) (startCell c) ∧
    tally takes (refresher c) = 3 ∧ tally (split .learn) (refresher c) = 1 := by
  have hh : affordable (startCell c) (refresh c) ∧
      same (finish (startCell c) (refresh c)) (startCell c) ∧
      tally takes (refresher c) = 3 ∧ tally (split .learn) (refresher c) = 1 := by
    cases c <;>decide
  exact ⟨(agree hh.2.1) ▸ legal hh.1,hh.2.2⟩

def staged (c : Bool) : ℕ → List S
  | 0 => []
  | n+1 => refresher c ++ staged c n

theorem stages (c : Bool) (n : ℕ) :
    Steps (cap 0) feeTable (startCell c) (staged c n) (startCell c) ∧
    tally takes (staged c n) = 3*n ∧ tally (billed feeTable .learn) (staged c n) = n := by
  rw [pieces]
  induction n with
  | zero => exact ⟨.nil _,rfl,rfl⟩
  | succ n ih =>
    obtain ⟨hs,hi,hb⟩ := one c
    refine ⟨hs.append ih.1,?_⟩
    simp only [staged,tally,List.map_append,List.sum_append] at hi hb ⊢
    obtain ⟨hh,hj⟩ := ih.2
    unfold tally at hh hj
    omega

theorem available (m n : ℕ) (c : Bool) :
    Steps (cap m) feeTable (reserve m (startCell c))
      (((staged c n) ++ expand (startCell c) (ready c)).map (liftStep m))
      (reserve m (settled (!c))) := bank m (((stages c n).1).append (paid c))

end Line
end RenewableSelfRevision.Commit

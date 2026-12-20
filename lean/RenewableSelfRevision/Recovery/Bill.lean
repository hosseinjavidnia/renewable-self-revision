import RenewableSelfRevision.Recovery.Accounts
noncomputable section
namespace RenewableSelfRevision.Recovery
open Filter Set Topology Real RenewableSelfRevision.Learning RenewableSelfRevision.Formation
open scoped RealInnerProductSpace Classical

variable {i : Plant} {C p ε : ℝ}

namespace Account
/-- Each instruction allocates, releases, or leaves occupied storage.
A final disposal vacates the slot even when its occupant failed. -/
inductive Memory where
  | acquire (k : ℕ)
  | release (k : ℕ)
  | clear

def update (m : ℕ) : Memory → ℕ
  | .acquire k => m+k
  | .release k => m-k
  | .clear => 0
def increment (m : ℕ) : Memory → ℤ
  | .acquire k => k
  | .release k => -(k:ℤ)
  | .clear => -(m:ℤ)
def trace (m : ℕ) : List Memory → List ℤ
  | [] => []
  | a::l => increment m a :: trace (update m a) l
def valid (M m : ℕ) : List Memory → Prop
  | [] => m ≤ M
  | a::l => m ≤ M ∧ (∀ k, a = .release k → k ≤ m) ∧ valid M (update m a) l

theorem memory {M m : ℕ} {l : List Memory} (h : valid M m l) (n : ℕ) :
    (l.take n).foldl update m ≤ M ∧
    (((l.take n).foldl update m:ℕ):ℤ) = m+((trace m l).take n).sum := by
  induction l generalizing m n with
  | nil => simp [trace];exact h
  | cons a l ih =>
    obtain ⟨hl,hu,hh⟩ := h
    cases n with
    | zero => simp [hl]
    | succ n =>
      obtain ⟨hb,he⟩ := ih hh n
      simp only [trace,List.take_succ_cons,List.foldl_cons,List.sum_cons]
      rw [he]
      refine ⟨hb,?_⟩
      cases a with
      | acquire => simp [update,increment];omega
      | release k => specialize hu k rfl;simp [update,increment];omega
      | clear => simp [update,increment]

/-- Reservation covers both schedules, including the path on which the
attempted replenishment at the read tick admits no inputs. -/
theorem through_timeout {K pref rest work : ℕ} (h : pref+rest ≤ K)
    (u : ℕ) (hu : work+pref = (Sizing.tank K).W) :
    let B := Sizing.tank K
    let read := min B.W (work+u)
    rest+B.a+B.b ≤ read ∧ (read=B.W ↔ pref ≤ u) ∧
    0.85 ≤ (((read-rest-B.a-B.b:ℕ):ℝ)+1)/(B.W+2) ∧
    ∀ j ≤ rest+B.a+B.b, j ≤ read := by
  intro B read
  have hh : rest+B.a+B.b ≤ read := by
    unfold read B Sizing.tank;unfold Sizing.tank at hu;simp only at hu ⊢;omega
  refine ⟨hh,by unfold read;change work+pref = B.W at hu;omega,?_,fun j hj => hj.trans hh⟩
  apply Leaf.margin (d:=pref+rest+B.a+B.b)
  · unfold B Sizing.tank;simp
  · unfold B Sizing.tank;simp only;omega
  change work+pref = B.W at hu
  unfold read;omega

end Account
end RenewableSelfRevision.Recovery

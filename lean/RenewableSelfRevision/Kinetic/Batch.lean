import RenewableSelfRevision.Kinetic.Bench

noncomputable section
namespace RenewableSelfRevision.Kinetic.Bench
open Chamber Set
open scoped Classical

variable {n m w u : ℕ} {f : Bool → ℕ}

theorem fit (hw : w ≤ (cap n m).work) (hu : u ≤ n*m) (hf : ∀ b, f b ≤ n) (p : Bool) :
    Chamber.Bounded (cap n m) (ready w u f p) := by
  simpa [Chamber.Bounded,ready,cap,hf] using And.intro hw (Int.ofNat_le.mpr hu)

theorem supports (n m w u : ℕ) (f : Bool → ℕ) (p : Bool) :
    Live (cap n m) (ready w u f p) := by simp [Live,ready,cap]

theorem attempt (hw : w+(4+m) ≤ (cap n m).work) (hu : u+m ≤ n*m) (hf : ∀ b, f b < n)
    (i : ℕ) (e : Outcome) :
    Steps (cap n m) (charges m) (ready (w+(4+m)) u f)
      (cycle m w u i f e) (ready w (u+m) (tally f e)) := by
  have hg (b) := (hf b).le
  have hi (b) : tally f e b ≤ n := by unfold tally; split; exact hf b; exact hg b
  have h₁ : out (charges m) (issue (ready (w+(4+m)) u f) (.instruction .control i ())) =
      ready (w+4) (u+m) f := by
    simp [issue,ready,out,charges,cost,input,slots,edit,←add_assoc]
  have h₂ : out (charges m) (issue (ready (w+4) (u+m) f) (.reaction (.load ()))) =
      ready (w+3) (u+m) f true := by
    simp [issue,ready,out,charges,cost,input,slots,edit,fee,react]
  have h₃ := destination (w:=w) (m:=m) (by omega) hu hf e
  have h₄ : out (charges m) (issue (ready (w+2) (u+m) (tally f e)) (.reaction .readout)) =
      ready w (u+m) (tally f e) := by
    simp [issue,ready,out,charges,cost,input,slots,edit,fee,react]
  unfold cycle
  refine Steps.cons (r:=issue (ready (w+(4+m)) u f) (.instruction .control i ())) ?_ ?_
  · exact ⟨fit hw (u:=u) (by omega) hg false, supports .., rfl, trivial,
    by simp [issue,ready,cost,charges]; omega,by rw [h₁]; exact fit (by omega) hu hg _⟩
  rw [h₁]
  refine Steps.cons (r:=issue (ready (w+4) (u+m) f) (.reaction (.load ()))) ?_ ?_
  · exact ⟨fit (by omega) hu hg _,supports ..,rfl,⟨rfl,rfl,rfl⟩,
    by simp [issue,ready,cost,fee,charges],by rw [h₂]; exact fit (by omega) hu hg _⟩
  rw [h₂]
  refine .cons h₃.1 ?_
  rw [h₃.2]
  refine Steps.cons (r:=issue (ready (w+2) (u+m) (tally f e)) (.reaction .readout)) ?_ ?_
  · exact ⟨fit (by omega) hu hi _,supports ..,rfl,trivial,
    by simp [issue,ready,cost,fee,charges],by rw [h₄]; exact fit (by omega) hu hi _⟩
  rw [h₄]
  exact .nil _

def finish : List Outcome → (Bool → ℕ) → (Bool → ℕ)
  | [],f => f
  | e::r,f => finish r (tally f e)

def word (m : ℕ) : List Outcome → ℕ → (Bool → ℕ) → List Row
  | [],_,_ => []
  | e::r,u,f =>
    cycle m (r.length*(4+m)) u r.length f e ++ word m r (u+m) (tally f e)

def available (n m : ℕ) : List Outcome → ℕ → (Bool → ℕ) → Prop
  | [],_,_ => True
  | e::r,u,f =>
    (∀ y : Outcome, Enabled (cap n m) (charges m) (test (r.length*(4+m)) (u+m) f y)) ∧
    available n m r (u+m) (tally f e)

theorem all (r : List Outcome) (hu : u+r.length*m ≤ n*m)
    (hf : ∀ b, f b + r.length ≤ n) :
    Steps (cap n m) (charges m) (ready (r.length*(4+m)) u f) (word m r u f)
      (ready 0 (u+r.length*m) (finish r f)) ∧ available n m r u f := by
  induction r generalizing u f with
  | nil => simp [word,finish,available]; exact .nil _
  | cons e r ih =>
    rw [List.length_cons, Nat.succ_mul,←add_assoc,add_right_comm] at hu
    simp only [List.length_cons] at hf
    have hg (b) : f b < n := by have := hf b; omega
    have hb (b) : tally f e b + r.length ≤ n := by
      have := hf b
      unfold tally
      split <;> omega
    have hw : r.length*(4+m)+(4+m) ≤ (cap n m).work := by
      rw [←Nat.succ_mul]
      have h : r.length+1 ≤ n := by have := hf true; omega
      exact (Nat.mul_le_mul_right _ h).trans (Nat.le_add_left _ _)
    have hm : u+m ≤ n*m := by omega
    obtain ⟨ht,hh⟩ := ih hu hb
    rw [word,finish,available,List.length_cons,Nat.succ_mul,Nat.succ_mul,
      ←add_assoc u,add_right_comm u]
    exact ⟨(attempt hw hm hg _ _).append ht,
      fun y => (destination (by omega) hm hg y).1,hh⟩

theorem batch (m : ℕ) (r : List Outcome) :
    Steps (cap r.length m) (charges m) (initial r.length m)
      (build r.length m :: word m r 0 0)
      (ready 0 (r.length*m) (finish r 0)) ∧ available r.length m r 0 0 := by
  obtain ⟨ht,hh⟩ := all (n:=r.length) (m:=m) (u:=0) (f:=0) r (by simp) (by simp)
  rw [zero_add] at ht
  exact ⟨(start _ _).append ht,hh⟩

end RenewableSelfRevision.Kinetic.Bench

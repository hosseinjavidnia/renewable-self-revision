import RenewableSelfRevision.Supply.Broken

/-! Pathwise simultaneous comparison of uses and uses plus stock.
The capture flag acts after a decision and a purge acts last. -/
noncomputable section
namespace RenewableSelfRevision.Supply
open Finset Matrix Sparse Filter Topology
open scoped Classical

abbrev Tick := Flag × Bool
def finishStep (M h a : ℕ) (f : Tick) :=
  if f.2 then 0 else refill M (h-a) f.1

def funded (M : ℕ) : ℕ → List Tick → ℕ
  | _, [] => 0
  | h, t::w => take h t.1 + funded M (finishStep M h (take h t.1) t) w

def attainable (M : ℕ) : ℕ → List Tick → ℕ → ℕ → Prop
  | h, [], n, k => n=0 ∧ k=h
  | h, t::w, n, k => ∃ a ≤ take h t.1, ∃ m,
      n=a+m ∧ attainable M (finishStep M h a t) w m k

def leftOver (M : ℕ) : ℕ → List Tick → ℕ
  | h, [] => h
  | h, t::w => leftOver M (finishStep M h (take h t.1) t) w

variable {M B i j k l h n m a : ℕ} {t : Tick} {w : List Tick}

theorem affordable (M h : ℕ) (w : List Tick) :
    attainable M h w (funded M h w) (leftOver M h w) := by
  induction w generalizing h with
  | nil => exact ⟨rfl,rfl⟩
  | cons t w ih => exact ⟨_,le_rfl,_,rfl,ih _⟩

theorem leads_step (hi : i ≤ j) (hf : i+h ≤ j+k) (hm : M ≤ B)
    (ha : a ≤ take h t.1) :
    i+a ≤ j+take k t.1 ∧
    i+a+finishStep M h a t ≤ j+take k t.1+finishStep B k (take k t.1) t := by
  unfold take at *
  unfold finishStep refill
  split <;> omega

theorem leads (hi : i ≤ j) (hf : i+h ≤ j+k) (hm : M ≤ B)
    (hc : attainable M h w n l) :
    i+n ≤ j+funded B k w ∧ i+n+l ≤ j+funded B k w+leftOver B k w := by
  induction w generalizing i j h n k with
  | nil => simp only [attainable] at hc; simp [hc,funded,leftOver,hi,hf]
  | cons t w ih =>
    obtain ⟨a,ha,m,rfl,hc⟩ := hc
    obtain ⟨h1,h2⟩ := leads_step hi hf hm (t:=t) ha
    simpa only [funded,leftOver,add_assoc] using ih h1 h2 hc

theorem greedy_count (hm : M ≤ B) (hh : h ≤ k) (hc : attainable M h w n l) :
    n ≤ funded B k w := by
  simpa using (leads (le_refl 0) (Nat.add_le_add_left hh 0) hm hc).1

theorem funded_mono (hm : M ≤ B) (hh : h ≤ k) (w : List Tick) :
    funded M h w ≤ funded B k w := greedy_count hm hh (affordable M h w)

theorem funded_dry (M h : ℕ) (w : List Flag) :
    funded M h (w.map (fun f => (f,false))) = uses M h w := by
  induction w generalizing h <;> simp [funded,finishStep,uses,after, *]

theorem funded_le (M h : ℕ) (w : List Tick) : funded M h w ≤ w.length := by
  induction w generalizing h with
  | nil => exact le_rfl
  | cons t w ih =>
    simp only [funded,List.length_cons]
    have := ih (finishStep M h (take h t.1) t)
    have := take_le h t.1
    omega

theorem funded_stable (h1 : h+w.length ≤ M) (h2 : h+w.length ≤ B) :
    funded M h w = funded B h w := by
  induction w generalizing h with
  | nil => rfl
  | cons t w ih =>
    have h3 : t.1.2.toNat ≤ 1 := by cases hv : t.1.2 <;> simp
    simp only [List.length_cons] at h1 h2
    have he (m : ℕ) (hm : h+w.length.succ ≤ m) :
        finishStep m h (take h t.1) t = if t.2 then 0 else h-take h t.1+t.1.2.toNat := by
      unfold finishStep refill
      rw [min_eq_right (by omega)]
    rw [funded,funded,he _ h1,he _ h2]
    congr 1
    exact ih (by split <;> omega) (by split <;> omega)

theorem conserved (hc : attainable M h w n l) :
    n+l ≤ h + (w.map fun t => t.1.2.toNat).sum := by
  induction w generalizing h n with
  | nil => simp only [attainable] at hc; simp [hc]
  | cons t w ih =>
    obtain ⟨a,ha,m,rfl,hc⟩ := hc
    have hu := ih hc
    simp only [List.map_cons,List.sum_cons]
    unfold take at ha
    unfold finishStep refill at hu
    split at hu <;> omega

end RenewableSelfRevision.Supply

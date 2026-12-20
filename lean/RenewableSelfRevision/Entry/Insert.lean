import RenewableSelfRevision.Entry.Family

/-! Composition and repetition of insertions anchored to an original
witness. A common visit to each used site is retained at every stage. -/
set_option autoImplicit false
noncomputable section
namespace RenewableSelfRevision.Entry.Graph.Family
open Filter Finset Real Markov
open scoped Topology Classical
variable {S E : Type*} {G : Graph S E} {i j z : S}
    (A : G.Family i j)

def Adds (n : ℕ) (u : E → ℝ) (c : ℝ) :=
  ∀ B : G.Family i j, (∀ z, A.seen z → B.seen z) →
    ∀ x, B.includes x → ∃ D : G.Family i j,
      D.n = B.n + n ∧ (∀ z, A.seen z → D.seen z) ∧
      D.includes (x + u) ∧ log B.mass + c ≤ log D.mass

theorem none : A.Adds 0 0 0 := by
  intro B h x hx
  exact ⟨B,rfl,h,by simpa using hx,by simp⟩

theorem anchored (L : G.Family z z) (hz : A.seen z)
    {u : E → ℝ} (h : L.includes u) {c : ℝ} (hc : c ≤ log L.mass) :
    A.Adds L.n u c := by
  intro B hB x hx
  obtain ⟨k,hk⟩ := hB z hz
  exact ⟨B.insertAt L hk,rfl,fun y hy => B.insert_seen L hk y (hB y hy),
    B.insert_counts L hk hx h,(add_le_add le_rfl hc).trans_eq (B.insert_log L hk).symm⟩

variable {A} {n m : ℕ} {u v : E → ℝ} {a b : ℝ}

theorem Adds.add (h : A.Adds n u a) (k : A.Adds m v b) :
    A.Adds (n+m) (u+v) (a+b) := by
  intro B hB x hx
  obtain ⟨C,h1,h2,h3,h4⟩ := h B hB x hx
  obtain ⟨D,g1,g2,g3,g4⟩ := k C h2 _ h3
  exact ⟨D,by rw [g1,h1,add_assoc],g2,by rwa [←add_assoc],by linarith⟩

theorem Adds.repeat (h : A.Adds n u a) (k : ℕ) :
    A.Adds (k*n) ((k:ℝ) • u) (k*a) := by
  induction k with
  | zero => simpa using A.none
  | succ k ih => simpa [Nat.succ_mul,add_smul,add_mul] using ih.add h

theorem Adds.sum {ι : Type*} (L : Finset ι) (N : ι → ℕ) (x : ι → E → ℝ) (c : ι → ℝ)
    (h : ∀ a ∈ L, A.Adds (N a) (x a) (c a)) :
    A.Adds (∑ a ∈ L, N a) (∑ a ∈ L, x a) (∑ a ∈ L, c a) := by
  induction L using Finset.induction_on with
  | empty => simpa using A.none
  | @insert a L ha ih =>
    rw [sum_insert ha,sum_insert ha,sum_insert ha]
    exact (h a (mem_insert_self ..)).add (ih fun b hb => h b (mem_insert_of_mem hb))

theorem Adds.realize (h : A.Adds n u a) :
    ∃ B : G.Family i j, B.n = A.n+n ∧ B.includes u ∧ log A.mass+a ≤ log B.mass := by
  obtain ⟨B,h1,_,h2,h3⟩ := h A (fun _ => id) 0 A.zero
  rw [zero_add] at h2
  exact ⟨B,h1,h2,h3⟩

end RenewableSelfRevision.Entry.Graph.Family

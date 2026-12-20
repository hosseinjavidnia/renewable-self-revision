import RenewableSelfRevision.Sparse.Growth

/-! Masking both ends makes isolated deleted states harmless.  The
initial distribution is also masked, including at time zero. -/
noncomputable section
namespace RenewableSelfRevision.Sparse
open Finset Matrix Relation Filter Real
open scoped Classical Topology
variable {S : Type*} (D : Set S) (K : Matrix S S ℝ) (u : S → ℝ)

def mask : Matrix S S ℝ :=
  Matrix.of fun i j => if i ∈ D ∧ j ∈ D then K i j else 0
def keep (i : S) := if i ∈ D then u i else 0
def projection [DecidableEq S] : Matrix S S ℝ := diagonal fun i => if i ∈ D then 1 else 0

variable {D K u} {i j : S}

theorem mask_nn (D : Set S) (nn : NN K) : NN (mask D K) := by
  intro i j
  rw [mask,Matrix.of_apply]
  split; exact nn _ _; exact le_rfl

theorem keep_nn (D : Set S) (hu : 0 ≤ u) : 0 ≤ keep D u := by
  intro i
  rw [keep]
  split; exact hu _; exact le_rfl

theorem mask_edge : edge (mask D K) i j ↔ i ∈ D ∧ j ∈ D ∧ edge K i j := by
  by_cases hi : i ∈ D <;> by_cases hj : j ∈ D <;> simp [edge,mask,hi,hj]

theorem mask_reach (h : reach (mask D K) i j) : reach K i j :=
  ReflTransGen.mono (fun _ _ h' => (mask_edge.mp h').2.2) h

theorem mask_in (h : reach (mask D K) i j) (hi : i ∈ D) : j ∈ D := by
  rcases h.cases_tail with rfl|⟨k,_,he⟩
  · exact hi
  exact (mask_edge.mp he).2.1

theorem mask_subset (D : Set S) (K : Matrix S S ℝ) (i : S) :
    component (mask D K) i ⊆ component K i := fun _ h => ⟨mask_reach h.1,mask_reach h.2⟩

theorem mask_active (h : active (mask D K) (keep D u) i) : i ∈ D ∧ active K u i := by
  obtain ⟨j,hj,h⟩ := h
  by_cases hj' : j ∈ D
  · rw [keep,if_pos hj'] at hj
    exact ⟨mask_in h hj',j,hj,mask_reach h⟩
  simp [keep,hj'] at hj

theorem full_component (h : component K i ⊆ D) :
    component (mask D K) i = component K i := by
  have hh (x y : component K i) : reach (mask D K) x.val y.val :=
    (irreducible K i x y).lift Subtype.val
      (fun a b he => mask_edge.mpr ⟨h a.property,h b.property,he⟩)
  exact (mask_subset _ _ _).antisymm fun j hj =>
    ⟨hh ⟨i,self_mem _ _⟩ ⟨j,hj⟩,hh ⟨j,hj⟩ ⟨i,self_mem _ _⟩⟩

theorem full_block (h : component K i ⊆ D) :
    block (mask D K) (component K i) = block K (component K i) := by
  ext j k
  exact if_pos ⟨h j.property,h k.property⟩

variable [Fintype S]

theorem full_root (h : component K i ⊆ D) : root (mask D K) i = root K i := by
  rw [root,full_component h,full_block h,root]

variable [DecidableEq S]
theorem projection_mask (D : Set S) (K : Matrix S S ℝ) :
    mask D K = projection D * K * projection D := by
  ext i j
  rw [projection,mul_diagonal,diagonal_mul]
  by_cases hi : i ∈ D <;> by_cases hj : j ∈ D <;> simp [mask,hi,hj]

theorem projection_keep (D : Set S) (u : S → ℝ) :
    keep D u = u ᵥ* projection D := by
  ext i
  rw [projection,vecMul_diagonal]
  by_cases hi : i ∈ D <;> simp [keep,hi]

theorem idempotent (D : Set S) : projection D * projection D = projection D := by
  ext i j
  rw [projection,diagonal_mul]
  by_cases hi : i ∈ D <;> by_cases hj : i = j <;> simp_all

theorem projection_power (D : Set S) (K : Matrix S S ℝ) (n : ℕ) :
    projection D * mask D K ^ n = projection D * (K * projection D) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hh : projection D * mask D K = (projection D * K) * projection D := by
      rw [projection_mask,←Matrix.mul_assoc,←Matrix.mul_assoc,idempotent]
    rw [pow_succ',←Matrix.mul_assoc,hh,Matrix.mul_assoc (projection D * K),ih,pow_succ']
    simp only [Matrix.mul_assoc]

theorem numerator (D : Set S) (K : Matrix S S ℝ) (u : S → ℝ) (n : ℕ) :
    survival (mask D K) (keep D u) n = (u ᵥ* projection D) ⬝ᵥ ((K * projection D) ^ n *ᵥ 1) := by
  rw [survival,projection_keep,←dotProduct_mulVec,mulVec_mulVec,projection_power,
    ←mulVec_mulVec,dotProduct_mulVec]

end RenewableSelfRevision.Sparse

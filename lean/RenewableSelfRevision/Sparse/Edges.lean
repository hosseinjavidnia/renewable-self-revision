import RenewableSelfRevision.Sparse.Roots
import RenewableSelfRevision.Entry.Flow

/-! The projection to a matrix preserves reachability and aggregates
parallel edges only in the spectral calculation. -/
noncomputable section
namespace RenewableSelfRevision.Sparse
open Entry Finset Real Relation
open scoped Classical
variable {S E : Type*} [Fintype E] (G : Graph S E)

def kernel : Matrix S S ℝ :=
  Matrix.of fun i j => ∑ e, if G.src e = i ∧ G.dst e = j then G.p e else 0

theorem kernel_nn : NN (kernel G) := fun i j =>
  sum_nonneg fun e _ => by split; exact (G.pos _).le; exact le_rfl

theorem edge_kernel (i j : S) :
    edge (kernel G) i j ↔ ∃ e, G.src e = i ∧ G.dst e = j := by
  constructor
  · intro h
    by_contra! h'
    have hz : kernel G i j = 0 := by
      exact sum_eq_zero fun e _ => if_neg fun he => h' _ he.1 he.2
    exact h.ne' hz
  rintro ⟨e,rfl,rfl⟩
  apply sum_pos'
  · intro e' _
    split; exact (G.pos _).le; exact le_rfl
  exact ⟨e,mem_univ _,by simp [G.pos e]⟩

theorem reach_kernel (i j : S) : reach (kernel G) i j ↔ G.reaches i j := by
  constructor
  · intro h
    induction h with
    | refl => exact .refl _ _
    | tail _ he ih =>
      obtain ⟨e,rfl,rfl⟩ := (edge_kernel G _ _).mp he
      exact ih.trans (.step G e)
  rintro ⟨w,hw,rfl⟩
  induction w generalizing i with
  | nil => exact .refl
  | cons e w ih =>
    exact .head ((edge_kernel G _ _).mpr ⟨e,hw.1,rfl⟩) (ih _ hw.2)

theorem member_kernel (i j : S) : j ∈ component (kernel G) i ↔ G.same i j :=
  and_congr (reach_kernel G i j) (reach_kernel G j i)

variable [Fintype S]

theorem row_kernel (C : Set S) (v : S → ℝ) (i : S) :
    rowSum (kernel G) C v i = ∑ e, if G.src e = i ∧ G.dst e ∈ C then G.p e * v (G.dst e) else 0 := by
  simp only [rowSum,kernel,Matrix.of_apply,sum_mul,ite_mul,zero_mul,ite_sum_zero]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  rw [sum_eq_single (G.dst e)]
  · by_cases h : G.src e = i <;> simp [h]
  · intro j _ hj
    simp [Ne.symm hj]
  simp

theorem col_kernel (C : Set S) (l : S → ℝ) (j : S) :
    colSum (kernel G) C l j = ∑ e, if G.src e ∈ C ∧ G.dst e = j then l (G.src e) * G.p e else 0 := by
  simp only [colSum,kernel,Matrix.of_apply,mul_sum,mul_ite,mul_zero,ite_sum_zero]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  rw [sum_eq_single (G.src e)]
  · by_cases h : G.dst e = j <;> simp [h]
  · intro i _ hi
    simp [Ne.symm hi]
  simp

variable (v : S → ℝ)

def transition (e : E) :=
  if G.dst e ∈ component (kernel G) (G.src e) then
    G.p e * v (G.dst e) / (root (kernel G) (G.src e) * v (G.src e))
  else 0

theorem internal_pos (e : E) (h : G.dst e ∈ component (kernel G) (G.src e)) :
    0 < root (kernel G) (G.src e) :=
  root_positive (kernel_nn G) h ((edge_kernel G _ _).mpr ⟨e,rfl,rfl⟩)

theorem flow_internal {x : E → ℝ} (hx : G.Flow x) (e : E) (he : 0 < x e) :
    G.dst e ∈ component (kernel G) (G.src e) :=
  (member_kernel G _ _).mpr ⟨.step G e,G.return_edge x hx e he⟩

theorem transition_nn (hv : ∀ i, 0 < v i) (e : E) : 0 ≤ transition G v e := by
  rw [transition]
  split
  · exact div_nonneg (mul_pos (G.pos e) (hv _)).le (mul_nonneg (root_nn _ _) (hv _).le)
  exact le_rfl

theorem transition_pos (hv : ∀ i, 0 < v i) (e : E)
    (h : G.dst e ∈ component (kernel G) (G.src e)) : 0 < transition G v e := by
  rw [transition,if_pos h]
  exact div_pos (mul_pos (G.pos e) (hv _)) (mul_pos (internal_pos G e h) (hv _))

theorem transition_sum (he : ∀ i, rowSum (kernel G) (component (kernel G) i) v i =
    root (kernel G) i * v i) (i : S) :
    G.out (transition G v) i = (root (kernel G) i * v i) / (root (kernel G) i * v i) := by
  conv_rhs => lhs; rw [←he i,row_kernel]
  rw [Graph.out,sum_div]
  refine sum_congr rfl fun e _ => ?_
  by_cases h : G.src e = i
  · simp [transition,h,ite_div]
  simp [h]

end RenewableSelfRevision.Sparse

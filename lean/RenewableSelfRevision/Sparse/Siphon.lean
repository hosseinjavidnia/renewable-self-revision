import RenewableSelfRevision.Sparse.Readiness

/-! Physical support with a finite clock. The assay state can include
the time, all remaining budgets and the policy's internal memory. -/
noncomputable section
namespace RenewableSelfRevision.Sparse.Assay
open Finset Matrix Relation
open scoped Classical
variable {S X : Type*} [Fintype S] [Fintype X] [DecidableEq X]
  (K : Matrix X X ℝ) (F : Finset ℕ) (b : S → X) (T : ℕ → Matrix X S ℝ)

def step (i : X) : ℕ → X → Prop
  | 0,j => i = j
  | n+1,j => ∃ k, step i n k ∧ edge K k j

def success : Matrix S S ℝ :=
  Matrix.of fun i j => ∑ n ∈ F, ∑ k, (K ^ n) (b i) k * T n k j

def usable : Set S :=
  {i | ∃ n ∈ F, ∃ k j, step K (b i) n k ∧ 0 < T n k j}

def reliable (A : Matrix S S ℝ) (c : ℝ) := {i | c ≤ (A *ᵥ 1) i}

variable {K F b T}

theorem steps (nn : NN K) (n : ℕ) (i j : X) : step K i n j ↔ 0 < (K ^ n) i j := by
  induction n generalizing j with
  | zero =>
    rw [step,pow_zero,Matrix.one_apply]
    by_cases h : i = j <;> simp [h]
  | succ n ih =>
    rw [step,pow_succ,Matrix.mul_apply,sum_pos_iff_of_nonneg
      (fun k _ => mul_nonneg (pow_nn nn n _ _) (nn _ _))]
    constructor
    · rintro ⟨k,hk,hj⟩
      exact ⟨k,mem_univ _,mul_pos ((ih k).mp hk) hj⟩
    rintro ⟨k,_,hp⟩
    exact ⟨k,(ih k).mpr (pos_of_mul_pos_left hp (nn _ _)),
      pos_of_mul_pos_right hp (pow_nn nn n _ _)⟩

theorem support (nn : NN K) (hT : ∀ n ∈ F, ∀ k j, 0 ≤ T n k j) (i : S) :
    0 < (success K F b T *ᵥ 1) i ↔ i ∈ usable K F b T := by
  simp only [mulVec,dotProduct,Pi.one_apply,mul_one,success,Matrix.of_apply]
  have h (j : S) (n : ℕ) (hn : n ∈ F) (k : X) :
      0 ≤ (K ^ n) (b i) k * T n k j := mul_nonneg (pow_nn nn n _ _) (hT n hn k j)
  rw [sum_pos_iff_of_nonneg (fun j _ => sum_nonneg (fun n hn => sum_nonneg (fun k _ => h j n hn k)))]
  constructor
  · rintro ⟨j,_,hj⟩
    obtain ⟨n,hn,hp⟩ := (sum_pos_iff_of_nonneg
      (fun n hn => sum_nonneg (fun k _ => h j n hn k))).mp hj
    obtain ⟨k,_,hk⟩ := (sum_pos_iff_of_nonneg (fun k _ => h j n hn k)).mp hp
    exact ⟨n,hn,k,j,(steps nn _ _ _).mpr (pos_of_mul_pos_left hk (hT n hn _ _)),
      pos_of_mul_pos_right hk (pow_nn nn n _ _)⟩
  rintro ⟨n,hn,k,j,hk,hj⟩
  exact ⟨j,mem_univ _,sum_pos' (fun n hn => sum_nonneg (fun k _ => h j n hn k))
    ⟨n,hn,sum_pos' (fun k _ => h j n hn k) ⟨k,mem_univ _,mul_pos ((steps nn _ _ _).mp hk) hj⟩⟩⟩

theorem reliability_support (nn : NN K) (hT : ∀ n ∈ F, ∀ k j, 0 ≤ T n k j) {c : ℝ}
    (hc : 0 < c) : reliable (success K F b T) c ⊆ usable K F b T :=
  fun i hi => (support nn hT i).mp (hc.trans_le hi)

theorem structurally_sufficient (nn : NN K) (hT : ∀ n ∈ F, ∀ k j, 0 ≤ T n k j) (U A : Set S) :
    (∀ i ∈ U, i ∈ A → 0 < (success K F b T *ᵥ 1) i) ↔ U ∩ A ⊆ usable K F b T := by
  exact ⟨fun h i hi => (support nn hT i).mp (h i hi.1 hi.2),
    fun h i hi hi' => (support nn hT i).mpr (h ⟨hi,hi'⟩)⟩

omit [Fintype X] [DecidableEq X] in
theorem persists {A : Set X} (hs : ∀ i j, edge K i j → j ∈ A → i ∈ A)
    {i j : X} (h : reach K i j) (hi : i ∉ A) : j ∉ A := by
  induction h with
  | refl => exact hi
  | tail _ he ih => exact fun hj => ih (hs _ _ he hj)

theorem siphon (nn : NN K) (hT : ∀ n ∈ F, ∀ k j, 0 ≤ T n k j)
    (A : Set X) (hs : ∀ i j, edge K i j → j ∈ A → i ∈ A)
    (ha : ∀ n ∈ F, ∀ k j, 0 < T n k j → k ∈ A) {i : S} (hi : b i ∉ A) :
    ¬ 0 < (success K F b T *ᵥ 1) i := by
  intro hp
  obtain ⟨n,hn,k,j,hk,hj⟩ := (support nn hT i).mp hp
  exact persists hs (pos_reach nn n ((steps nn _ _ _).mp hk)) hi (ha n hn _ _ hj)

end RenewableSelfRevision.Sparse.Assay

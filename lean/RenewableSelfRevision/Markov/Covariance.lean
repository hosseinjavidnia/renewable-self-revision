import RenewableSelfRevision.Markov.Corrected

noncomputable section
namespace RenewableSelfRevision.Markov.Law
open Finset
open scoped InnerProductSpace
variable {S A E : Type*} [Fintype S] [Fintype A] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (Q : Law S A) (o : S)

/-- The second moment operator. Use on the corrected increments with zero row means. -/
def scatter (M : S → A → E) : E →ₗ[ℝ] E where
  toFun x := ∑ i, Q.weight o i • ∑ a, Q.p i a • (⟪M i a,x⟫_ℝ • M i a)
  map_add' x y := by
    simp only [inner_add_right,add_smul,smul_add,sum_add_distrib]
  map_smul' c x := by
    simp only [RingHom.id_apply,real_inner_smul_right,mul_smul,smul_sum]
    exact sum_congr rfl fun i _ => by
      exact sum_congr rfl fun a _ => by rw [smul_comm c (Q.weight o i), smul_comm c (Q.p i a)]

theorem scatter_diag (M : S → A → E) (x : E) :
    ⟪Q.scatter o M x,x⟫_ℝ = ∑ i, Q.weight o i * ∑ a, Q.p i a * ⟪M i a,x⟫_ℝ^2 := by
  simp only [scatter,LinearMap.coe_mk,AddHom.coe_mk,sum_inner,real_inner_smul_left,sq]

theorem scatter_nn (M : S → A → E) (x : E) : 0 ≤ ⟪Q.scatter o M x,x⟫_ℝ := by
  rw [scatter_diag]
  exact sum_nonneg fun i _ => mul_nonneg (Q.weight_pos o i).le
    (sum_nonneg fun a _ => mul_nonneg (Q.nn _ _) (sq_nonneg _))

theorem scatter_zero (M : S → A → E) (x : E) :
    ⟪Q.scatter o M x,x⟫_ℝ = 0 ↔ ∀ i a, 0 < Q.p i a → ⟪M i a,x⟫_ℝ = 0 := by
  rw [scatter_diag]
  have nn (i : S) (a : A) := mul_nonneg (Q.nn i a) (sq_nonneg ⟪M i a,x⟫_ℝ)
  constructor
  · intro h i a ha
    have e := (sum_eq_zero_iff_of_nonneg (fun j _ => mul_nonneg (Q.weight_pos o j).le
      (sum_nonneg fun k _ => nn j k))).mp h i (mem_univ _)
    have g := (mul_eq_zero.mp e).resolve_left (Q.weight_pos o i).ne'
    have h' := (sum_eq_zero_iff_of_nonneg (fun k _ => nn i k)).mp g a (mem_univ _)
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp h').resolve_left ha.ne')
  · intro h
    apply sum_eq_zero
    intro i _
    apply mul_eq_zero_of_right
    apply sum_eq_zero
    intro a _
    rcases (Q.nn i a).eq_or_lt with he|ha
    · rw [← he,zero_mul]
    · rw [h i a ha]; ring

theorem scatter_step [FiniteDimensional ℝ E] (M : S → A → E) (i : S) (a : A)
    (ha : 0 < Q.p i a) : M i a ∈ LinearMap.range (Q.scatter o M) := by
  let R := LinearMap.range (Q.scatter o M)
  have incl : M i a ∈ Rᗮᗮ := by
    apply (Submodule.mem_orthogonal ..).mpr
    intro z hz
    have eq := (Submodule.mem_orthogonal R z).mp hz (Q.scatter o M z)
      (LinearMap.mem_range.mpr ⟨z,rfl⟩)
    rw [real_inner_comm]
    exact (Q.scatter_zero o M z).mp eq i a ha
  rwa [Submodule.orthogonal_orthogonal] at incl

theorem scatter_path [FiniteDimensional ℝ E] (M : S → A → E) {i : S} {w : List A}
    (h : Q.admissible i w) : Q.accumulated M i w ∈ LinearMap.range (Q.scatter o M) := by
  induction w generalizing i with
  | nil => exact Submodule.zero_mem _
  | cons a w ih => exact Submodule.add_mem _ (Q.scatter_step o M i a h.1) (ih h.2)

theorem corrected_support [FiniteDimensional ℝ E] (Y : S → A → E) {i : S} {w : List A}
    (h : Q.admissible i w) :
    Q.accumulated Y i w + Q.corrector o (Q.row Y) (Q.last i w) - Q.corrector o (Q.row Y) i ∈
    LinearMap.range (Q.scatter o (Q.correct o Y)) := by
  rw [← telescope]
  exact Q.scatter_path o _ h

theorem directional_positive (Y : S → A → E) (x : E) {i : S} {w : List A}
    (h : Q.admissible i w) (hc : Q.last i w = i) (hp : 0 < ⟪Q.accumulated Y i w,x⟫_ℝ) :
    0 < ⟪Q.scatter o (Q.correct o Y) x,x⟫_ℝ := by
  refine (Q.scatter_nn o _ _).lt_of_ne fun hz => ?_
  have h0 := (Q.scatter_zero o _ _).mp hz.symm
  have zero (j : S) (v : List A) (hv : Q.admissible j v) :
      ⟪Q.accumulated (Q.correct o Y) j v,x⟫_ℝ = 0 := by
    induction v generalizing j with
    | nil => simp [accumulated]
    | cons a v ih => rw [accumulated,inner_add_left,h0 j a hv.1,ih _ hv.2,zero_add]
  have z := zero i w h
  rw [Q.no_endpoint_charge o Y i w hc] at z
  exact hp.ne' z

end RenewableSelfRevision.Markov.Law

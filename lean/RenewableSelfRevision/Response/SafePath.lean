import RenewableSelfRevision.Response.Safety

noncomputable section
namespace RenewableSelfRevision.Response
open Filter Topology Set Real Finset
open scoped Classical
open RenewableSelfRevision.Predictor
open scoped Matrix Matrix.Norms.Operator NNReal
variable {S : Type*} [Fintype S]

def avoids (P : Matrix S S ℝ) (G : Set S) : ℕ → S → ℝ
  | 0 => fun i => if i ∈ G then 1 else 0
  | n+1 => fun i => if i ∈ G then ∑ j, P i j * avoids P G n j else 0

theorem avoids_eq (P : Matrix S S ℝ) (G : Set S) (n : ℕ) (i : S) :
    avoids P G n i = live G ((killed G P)^n) i := by
  induction n generalizing i with
  | zero =>
    by_cases h : i ∈ G <;> simp [avoids,live,h]
  | succ n ih =>
    simp only [avoids]
    by_cases h : i ∈ G
    · rw [if_pos h,live,dif_pos h,pow_succ',←Matrix.mulVec_mulVec,
        ← Fintype.sum_subtype_add_sum_subtype (fun j => j ∈ G)]
      have he : (∑ j : {x // x ∉ G}, P i j * avoids P G n j) = 0 := by
        apply sum_eq_zero
        intro j _
        rw [ih,live,dif_neg j.2,mul_zero]
      rw [he,add_zero,Matrix.mulVec,dotProduct]
      apply sum_congr rfl
      intro j _
      rw [ih,live,dif_pos j.2]
      rfl
    simp [h,live]

omit [Fintype S] in
theorem killed_step (Q : Matrix S S ℝ) (G : Set S) (a : ℝ) :
    killed G (Step Q a) = Step (killed G Q) a := by
  ext i j
  simp [killed,Step,Matrix.one_apply,Subtype.ext_iff]

def totalSafe (ν : S → ℝ) (G : Set S) : Matrix G G ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun := safe ν G
    map_add' := by
      intro P Q
      simp only [safe_eq,alive,Matrix.vecMul_add,Pi.add_apply,sum_add_distrib]
    map_smul' := by
      intro r P
      simp only [safe_eq,alive,Matrix.vecMul_smul,Pi.smul_apply,smul_eq_mul,mul_sum]
      rfl }

theorem totalSafe_apply (ν : S → ℝ) (G : Set S) (K : Matrix G G ℝ) :
    totalSafe ν G K = safe ν G K := rfl

/-- Uniformisation gives the all-safe path sum, including the initial
state and every Poisson tick, even if the full process could return. -/
theorem whole_window (Q : Matrix S S ℝ) (G : Set S) (ν : S → ℝ)
    (t : ℝ) {a : ℝ} (ha : 0 < a) :
    HasSum (fun n => poisson (a*t) n * (∑ i, ν i * avoids (Step Q a) G n i))
      (safe ν G (flow (killed G Q) t)) := by
  have hh := (uniformization (killed G Q) ha t).mapL (totalSafe ν G)
  refine hh.congr_fun fun n => ?_
  simp only [map_smul,smul_eq_mul,avoids_eq,killed_step,totalSafe_apply,safe]
  congr 1
  apply sum_congr rfl
  intro i _
  congr 8
  apply Subsingleton.elim

end RenewableSelfRevision.Response







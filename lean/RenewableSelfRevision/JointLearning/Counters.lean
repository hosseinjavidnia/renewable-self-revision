import RenewableSelfRevision.JointLearning.Schedule
import RenewableSelfRevision.JointLearning.Alive

noncomputable section
namespace RenewableSelfRevision.JointLearning
open Filter Topology Set Real Finset
open scoped Classical
open RenewableSelfRevision.Learning RenewableSelfRevision.Latches RenewableSelfRevision.Predictor RenewableSelfRevision.Commit
variable (B : Tank) {r k q h d g t p : ℝ}

def tally (i : Fin 4) : B.State → ℕ
  | none => 0
  | some (l,r,w) => 2*(B.W+2)+![2*(w.val+1),2*(B.W+2),
      if l then B.W+2 else 2*(B.W+2),if r then B.W+2 else 2*(B.W+2)] i

theorem decoded (i : Fin 4) (x : B.State) :
    (tally B i x:ℝ) = 2*(B.W+2:ℝ)*(B.values i x+1) ∧ tally B i x ≤ 4*(B.W+2) := by
  rcases x with _|⟨l,r,w⟩
  · simp [tally,Tank.values]
  fin_cases i
  · simp [tally,Tank.values]
    constructor
    · field_simp
      ring
    omega
  · simp [tally,Tank.values]
    constructor
    · ring
    omega
  · cases l <;> simp [tally,Tank.values] <;> constructor <;> first | omega | ring
  cases r <;> simp [tally,Tank.values] <;> constructor <;> first | omega | ring

variable {X : Type} [Fintype X] (K : Window X B.State)
    (x : Fin (B.W^12) → X)

def partialCount (k : ℕ) (i : Fin 4) :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin (B.W^12) => j.val < k), tally B i (K.report (x j))

theorem exact_count (k : ℕ) (i : Fin 4) (hk : k ≤ B.W^12) :
    (partialCount B K x k i:ℝ) =
      2*(B.W+2:ℝ)*(book K B.values x k i + k) ∧
    partialCount B K x k i ≤ B.W^12*(4*(B.W+2)) := by
  let S := univ.filter (fun j : Fin (B.W^12) => j.val < k)
  have he : S.card = k := by
    have hu : S = Finset.univ.image (Fin.castLE hk) := by
      apply Finset.ext
      intro j
      simp only [S,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_image]
      constructor
      · intro h
        exact ⟨⟨j.val,h⟩,rfl⟩
      rintro ⟨i,rfl⟩
      exact i.isLt
    rw [hu,Finset.card_image_of_injective _ (Fin.castLE_injective hk),card_univ,Fintype.card_fin]
  unfold partialCount book
  constructor
  · rw [Nat.cast_sum]
    simp_rw [fun y => (decoded B i y).1,←mul_sum,sum_add_distrib,sum_const,
      nsmul_eq_mul,mul_one]
    rw [show (univ.filter (fun j : Fin (B.W^12) => j.val < k)).card=k from he]
  exact (sum_le_sum (s:=S) (fun j _ => (decoded B i (K.report (x j))).2)).trans (by
    simp [he];exact hk)

theorem fits (hW : 8 ≤ B.W) (k : ℕ) (i : Fin 4) (hk : k ≤ B.W^12) :
    partialCount B K x k i < 2^(Nat.log 2 (B.W^14) + 1) ∧
    (Nat.log 2 (B.W^14):ℝ)+1 ≤ (14+1)/Real.log 2 * Real.log B.W := by
  have hh : B.W^12*(4*(B.W+2)) ≤ B.W^14 := by
    rw [show (14:ℕ)=12+2 from rfl,pow_add]
    exact Nat.mul_le_mul_left _ (by nlinarith)
  simpa using register 14 (by omega : 2 ≤ B.W) ((exact_count B K x k i hk).2.trans hh)

end RenewableSelfRevision.JointLearning


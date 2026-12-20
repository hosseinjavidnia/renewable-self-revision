import RenewableSelfRevision.Sensitivity.Innovation

noncomputable section
namespace RenewableSelfRevision.Reversal
open Filter Finset Real Markov Markov.Law Perron Perron.Block
open scoped Classical

variable {S A : Type*} [Fintype A] {M N : Block S A}

/-- A bijection of resolved slots. Zero fillers permit different outdegrees.
Only positive slots constrain the origin and destination. -/
structure Match (M N : Block S A) where
  rev : S × A ≃ S × A
  support : ∀ i a, 0 < M.p i a ↔ 0 < N.p (rev (i,a)).1 (rev (i,a)).2
  origin : ∀ i a, 0 < M.p i a → (rev (i,a)).1 = M.dest i a
  target : ∀ i a, 0 < M.p i a → N.dest (rev (i,a)).1 (rev (i,a)).2 = i

namespace Match
variable (r : Match M N) [Fintype S]

theorem sum (f g : S → A → ℝ)
    (h : ∀ i a, f i a = g (r.rev (i,a)).1 (r.rev (i,a)).2) :
    ∑ i, ∑ a, f i a = ∑ i, ∑ a, g i a := by
  simpa only [Fintype.sum_prod_type,← h] using
    r.rev.sum_comp (fun j => g j.1 j.2)

variable [Nonempty S] (o : S)

def back (i : S) (a : A) :=
  let u := r.rev (i,a)
  N.eigen.law.weight o u.1 * N.eigen.q u.1 u.2 / N.eigen.law.weight o i

theorem back_nn (i : S) (a : A) : 0 ≤ r.back o i a := by
  exact div_nonneg
    (mul_nonneg (N.eigen.law.weight_pos _ _).le (N.eigen.q_nonneg _ _))
    (N.eigen.law.weight_pos _ _).le

theorem back_pos (i : S) (a : A) : 0 < r.back o i a ↔ 0 < M.p i a := by
  unfold back
  dsimp only
  rw [div_pos_iff_of_pos_right (N.eigen.law.weight_pos _ _),
    mul_pos_iff_of_pos_left (N.eigen.law.weight_pos _ _),N.eigen.q_pos,r.support]

theorem incoming (u : S → ℝ) :
    (∑ i, ∑ a, N.eigen.law.weight o i * r.back o i a * u i) =
    ∑ i, N.eigen.law.weight o i * u i := by
  have he := N.eigen.law.invariant o u
  rw [mean_weight,mean_weight] at he
  rw [← he]
  simp only [avg,mul_sum]
  apply r.sum
  intro i a
  by_cases hp : 0 < M.p i a
  · have hh : N.eigen.law.dest (r.rev (i,a)).1 (r.rev (i,a)).2 = i :=
      r.target _ _ hp
    rw [hh]
    unfold back
    dsimp only
    rw [mul_div_cancel₀ _ (N.eigen.law.weight_pos o i).ne',mul_assoc]
    rfl
  · have hz := le_antisymm (le_of_not_gt (mt (r.back_pos o i a).mp hp)) (r.back_nn o i a)
    have hq : N.eigen.law.p (r.rev (i,a)).1 (r.rev (i,a)).2 = 0 :=
      le_antisymm (le_of_not_gt (mt (N.eigen.q_pos _ _).mp (mt (r.support i a).mpr hp)))
        (N.eigen.q_nonneg _ _)
    simp [hz,hq]

theorem back_total (i : S) : ∑ a, r.back o i a = 1 := by
  have he := r.incoming o (fun j => if i = j then 1 else 0)
  simp only [← sum_mul,← mul_sum] at he
  simp at he
  exact (mul_right_inj' (N.eigen.law.weight_pos o i).ne').mp (by simpa using he)

end Match
end RenewableSelfRevision.Reversal

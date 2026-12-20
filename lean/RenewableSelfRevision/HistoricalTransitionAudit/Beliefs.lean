import RenewableSelfRevision.HistoricalDynamics.Bayes

namespace RenewableSelfRevision.HistoricalTransitionAudit.Beliefs
open Finset HistoricalDynamics.Bayes

variable {S A O : Type*} [Fintype S] [Fintype A] [Nonempty A] [Fintype O]
  (K : S → A → O → S → ℚ)

def byState : ℕ → (List O → A) → S → ℚ
  | 0,_,_ => 1
  | n+1,π,x => ∑ o, ∑ y, K x (π []) o y * byState n (fun t => π (o::t)) y

omit [Fintype O] [Fintype A] [Nonempty A] in
theorem branch (hK : ∀ x a o y, 0 ≤ K x a o y)
    (b : S → ℚ) (hb : ∀ x, 0 ≤ b x) (a : A) (o : O) (f : S → ℚ) :
    evidence K b a o * ∑ y, update K b a o y * f y =
      ∑ x, b x * ∑ y, K x a o y * f y := by
  have hn (y : S) : 0 ≤ mass K b a o y :=
    sum_nonneg fun x _ => mul_nonneg (hb x) (hK x a o y)
  simp_rw [mul_sum]
  rw [sum_comm (f:=fun x y => b x * (K x a o y * f y))]
  refine sum_congr rfl fun y _ => ?_
  simp_rw [←mul_assoc, ←sum_mul]
  congr 1
  change evidence K b a o * (mass K b a o y / evidence K b a o) = mass K b a o y
  by_cases h : evidence K b a o=0
  · have hl : mass K b a o y ≤ evidence K b a o :=
      single_le_sum (f:=mass K b a o) (fun x _ => hn x) (mem_univ _)
    rw [h,zero_mul]
    exact le_antisymm (hn _) (hl.trans h.le)
  field_simp

omit [Fintype A] [Nonempty A] in
theorem law (hK : ∀ x a o y, 0 ≤ K x a o y) (n : ℕ) (b : S → ℚ)
    (hb : ∀ x, 0 ≤ b x) (h : ∑ x, b x=1) (π : List O → A) :
    score K n b π = ∑ x, b x * byState K n π x := by
  induction n generalizing b π with
  | zero => simp [byState,score,h]
  | succ n ih =>
    rw [score]
    simp_rw [byState,mul_sum]
    rw [sum_comm (f:=fun x o => ∑ y, b x * (K x (π []) o y *
      byState K n (fun t => π (o::t)) y))]
    refine sum_congr rfl fun o _ => ?_
    have he : 0≤evidence K b (π []) o :=
      sum_nonneg fun _ _ => sum_nonneg fun x _ => mul_nonneg (hb x) (hK x _ _ _)
    simp_rw [←mul_sum]
    rw [←branch K hK b hb]
    rcases he.eq_or_lt with he|he
    · simp [←he]
    rw [ih (update K b (π []) o) (fun y => div_nonneg
      (sum_nonneg fun x _ => mul_nonneg (hb x) (hK x _ _ _)) he.le) (posterior K he)]

theorem attain (hK : ∀ x a o y, 0 ≤ K x a o y) (n : ℕ) (b : S → ℚ)
    (hb : ∀ x, 0 ≤ b x) (h : ∑ x, b x=1) :
    IsGreatest (Set.range fun π => ∑ x, b x * byState K n π x) (value K n b) := by
  obtain ⟨le,π,hπ⟩ := optimum K hK n b hb
  simp_rw [←law K hK n b hb h]
  exact ⟨⟨π,hπ⟩,by rintro _ ⟨π,rfl⟩; exact le π⟩

end RenewableSelfRevision.HistoricalTransitionAudit.Beliefs

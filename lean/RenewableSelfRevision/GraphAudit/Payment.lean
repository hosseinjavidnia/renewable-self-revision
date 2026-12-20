import RenewableSelfRevision.GraphAudit.Events
noncomputable section
namespace RenewableSelfRevision.GraphAudit
open Finset HistoricalFormation
open scoped Classical
variable {S : Type} [Fintype S] {R : S → S → Prop} {s r : S} {k : Rates} {E : ℕ}

omit [Fintype S] in
theorem sub (k : Rates) (A B : Finset (Tag S)) :
    ∑ j ∈ A ∪ B, weight k j ≤ ∑ j ∈ A, weight k j + ∑ j ∈ B, weight k j := by
  rw [← sum_union_inter]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ => nonnegative k _)

theorem upper (R : S → S → Prop) (s r : S) (k : Rates) (E : ℕ) (a : State S) :
    total R s r k E a ≤ cap k (Fintype.card S) := by
  have ha : ∑ j ∈ seed s a, weight k j ≤ k.start := by
    unfold seed; split
    · simpa only [sum_empty] using k.hs
    · simp [weight]
  have hb : ∑ j ∈ fitted r a, weight k j ≤ k.install := by
    unfold fitted; split
    · simp [weight]
    · simpa only [sum_empty] using k.hi.le
  have hc : ∑ j ∈ inflow s E a, weight k j ≤ k.credit := by
    unfold inflow; split
    · simp [weight]
    · simpa only [sum_empty] using k.hc.le
  have hd : ∑ j ∈ gains R a, weight k j ≤
      ((Fintype.card S * (Fintype.card S-1) : ℕ) : ℝ) * k.gain := by
    refine le_trans (sum_le_card_nsmul _ _ k.gain ?_) ?_
    · intro j hj
      obtain ⟨p,_,rfl⟩ := mem_image.mp hj
      exact le_rfl
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
      (card_image_le.trans (WitnessAudit.bound_edges R a.active))) k.hg.le
  have he : ∑ j ∈ losses a, weight k j ≤ (Fintype.card S:ℝ) * k.loss := by
    refine le_trans (sum_le_card_nsmul _ _ k.loss ?_) ?_
    · intro j hj
      obtain ⟨p,_,rfl⟩ := mem_image.mp hj
      exact le_rfl
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
      (card_image_le.trans (card_le_univ _))) k.hl
  let T := seed s a ∪ fitted r a
  let U := T ∪ inflow s E a
  let V := U ∪ gains R a
  have hu := (sub k (seed s a) (fitted r a)).trans (add_le_add ha hb)
  have hv := (sub k T (inflow s E a)).trans (add_le_add hu hc)
  have hw := (sub k U (gains R a)).trans (add_le_add hv hd)
  have hx := (sub k V (losses a)).trans (add_le_add hw he)
  unfold total cap
  exact (add_le_add le_rfl hx).trans (by linarith)

structure Prices where
  a : ℕ
  b : ℕ
  c : ℕ
  ha : 2 ≤ a
  hb : 2 ≤ b
  hc : 2 ≤ c

def price (p : Prices) : Tag S → ℕ
  | .activate | .gain .. => p.a
  | .lose .. => 0
  | .install => p.b
  | .credit => p.c
def waste (p : Prices) : Tag S → ℕ
  | .activate | .gain .. => p.a - 1
  | .lose .. => 1
  | .install => p.b - 1
  | .credit => p.c - 1
def value (a : State S) := a.active.card + a.installed.toNat + a.stock

theorem ledger {a : State S} {j : Tag S} (p : Prices) (h : j ∈ enabled R s r E a) :
    value (move s a j) + waste p j = value a + price p j ∧ 0 < waste p j := by
  rw [mem] at h
  have := p.ha
  have := p.hb
  have := p.hc
  cases j with
  | activate => simp [value,move,price,waste,card_insert_of_notMem h]; omega
  | gain i l => simp [value,move,price,waste,card_insert_of_notMem h.2.1]; omega
  | lose i =>
    have h' := card_erase_add_one (a:=i) (s:=a.active) h
    simp [value,move,price,waste]
    omega
  | install => simp [value,move,price,waste,h.2]; omega
  | credit => simp [value,move,price,waste]; omega

end RenewableSelfRevision.GraphAudit

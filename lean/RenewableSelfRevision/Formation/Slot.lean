import RenewableSelfRevision.Formation.Timing
open RenewableSelfRevision.Perron Filter Topology
noncomputable section
namespace RenewableSelfRevision.Formation.Supply
variable {S A : Type*} [Fintype S] [Nonempty S] [Fintype A]
  (s : Supply) (P : Block S A)

omit [Fintype S] [Nonempty S] in
theorem no_capacity (free : Bool) (n : ℕ) (i : S) :
    s.value P free 0 n i 0 = s.b^n := by
  induction n with
  | zero => simp [value]
  | succ n ih =>
    simp [value,attempt,load,ih,pow_succ]
    ring

/-- At the filled slot an offered deployment withdraws the packet
regardless of receipt. Only the branch with a receipt stays funded. -/
def filled (pass : Bool) : ℕ → (S → ℝ)
  | 0 => 1
  | n+1 => fun i =>
    (if pass then s.a else 0) * filled pass n i +
    s.u*s.q * P.op (filled pass n) i

def one (pass : Bool) := (if pass then s.a else 0) + s.u*s.q*s.v

theorem slot (root : P.eigen.root = s.v) (pass : Bool) (i : S) :
    Block.factor (fun n => s.filled P pass n i) = s.one pass := by
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ P.eigen.v Finset.univ_nonempty
  obtain ⟨l,_,hl⟩ := Finset.exists_min_image Finset.univ P.eigen.v Finset.univ_nonempty
  let a := if pass then s.a else 0
  let r := s.one pass
  have ha : 0 ≤ a := by unfold a; split; exact s.apos.le; exact le_rfl
  have hr : 0 ≤ r := add_nonneg ha (mul_pos (mul_pos s.hu s.hq) s.vpos).le
  let W := fun (k : S) (n : ℕ) => ((P.eigen.v k)⁻¹*r^n) • P.eigen.v
  have he (k : S) (n : ℕ) (x : S) :
      a * W k n x + s.u*s.q * P.op (W k n) x = W k (n+1) x := by
    simp only [W, Pi.smul_apply,smul_eq_mul,map_smul,P.eigen.row,root,pow_succ]
    unfold r one a
    ring
  have hh (n : ℕ) : W j n ≤ s.filled P pass n ∧ s.filled P pass n ≤ W l n := by
    induction n with
    | zero =>
      simp only [W, filled,pow_zero, mul_one]
      exact ⟨fun x => (inv_mul_le_one₀ (P.eigen.positive j)).mpr (hj x (Finset.mem_univ _)),
        fun x => (one_le_inv_mul₀ (P.eigen.positive l)).mpr (hl x (Finset.mem_univ _))⟩
    | succ n ih =>
      have h := (mul_pos s.hu s.hq).le
      constructor
      · intro x
        rw [← he]
        exact add_le_add (mul_le_mul_of_nonneg_left (ih.1 x) ha)
          (mul_le_mul_of_nonneg_left (P.op_mono ih.1 x) h)
      · intro x
        rw [← he]
        exact add_le_add (mul_le_mul_of_nonneg_left (ih.2 x) ha)
          (mul_le_mul_of_nonneg_left (P.op_mono ih.2 x) h)
  have he' (k : S) := mul_pos (inv_pos.mpr (P.eigen.positive k)) (P.eigen.positive i)
  have hb := Block.factor_bounds (he' j) (he' l) hr hr
    (u := fun n => s.filled P pass n i) (fun n => by
      rw [mul_right_comm _ _ (r^n), mul_right_comm (P.eigen.v l)⁻¹ _ (r^n)]
      exact ⟨(hh n).1 i,(hh n).2 i⟩)
  exact le_antisymm hb.2 hb.1

theorem stock_without_receipts (x draw : ℕ → ℕ) (n : ℕ)
    (h : ∀ i < n, draw i + x (i+1) ≤ x i) :
    (∑ i ∈ Finset.range n, draw i) + x n ≤ x 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.add_assoc]
    exact (Nat.add_le_add_left (h n (by omega)) _).trans (ih (fun i hi => h i (by omega)))

end RenewableSelfRevision.Formation.Supply

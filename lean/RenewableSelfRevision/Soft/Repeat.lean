import RenewableSelfRevision.Soft.Control
noncomputable section
namespace RenewableSelfRevision.Soft
open Filter Finset Topology Markov Markov.Law Real
variable {S A X : Type*} [Fintype A] (Q : Law S A) (R : Rule S A X)

def dominates (p β : ℝ) (n : ℕ) (u : ℝ) :=
  ∀ i z v, valid Q R p β n i z v → v ≤ u

variable {Q R} {n m : ℕ} {p β b c : ℝ}

theorem dominates.remove (hc : 0 < c) (h : dominates Q R p β m c) {i : S} {x : X} {v : ℝ}
    (hv : valid Q R p β (n+m) i x v) : valid Q R p β n i x (v/c) := by
  induction n generalizing i x v with
  | zero =>
    rw [zero_add] at hv
    rw [valid,div_le_iff₀ hc,one_mul]
    exact h i x v hv
  | succ n ih =>
    rw [Nat.succ_add,valid] at hv
    rw [valid]
    intro y hy he
    rw [div_le_iff₀ hc,sum_mul]
    simp_rw [mul_assoc]
    apply hv (fun a => y a * c) (fun _ => mul_nonneg (hy _) hc.le)
    intro a j z r d w ha hw
    have hh := he a j z r d (w/c) ha (ih hw)
    rw [← mul_div_assoc,div_le_iff₀ hc] at hh
    exact hh

theorem dominates.combine (h1 : dominates Q R p β n b) (h2 : dominates Q R p β m c)
    (hc : 0 < c) : dominates Q R p β (n+m) (b*c) := by
  intro i x v hv
  exact (div_le_iff₀ hc).mp (h1 _ _ _ (h2.remove hc hv))

theorem dominates.zero : dominates Q R p β 0 1 := by
  intro i x v hv
  rwa [valid] at hv

theorem dominates.blocks (h : dominates Q R p β n b) (hb : 0 < b) (k : ℕ) :
    dominates Q R p β (n*k) (b^k) := by
  induction k with
  | zero => rw [Nat.mul_zero,pow_zero]; exact dominates.zero
  | succ k ih => rw [Nat.mul_succ,pow_succ]; exact ih.combine h hb

theorem constant (hp : 0 ≤ p) (hp' : p ≤ 1) (hβ : 0 ≤ β) {K : ℝ}
    (hs : ∀ i x a j y r d, R i x a j y r d → r ≤ K) (m : ℕ) :
    dominates Q R p β m (exp (m*(β*K))) := by
  induction m with
  | zero => simp only [Nat.cast_zero,zero_mul,exp_zero]; exact dominates.zero
  | succ m ih =>
    intro i x v hv
    rw [valid] at hv
    let L := exp (((m+1:ℕ):ℝ)*(β*K))
    have hh := hv (fun _ => L) (fun _ => (exp_pos _).le)
    rw [← sum_mul,Q.total,one_mul] at hh
    apply hh
    intro a j y r d w ha hw
    have hn : 0 ≤ discount p d := by cases d <;> simp [discount,hp]
    have hu : discount p d ≤ 1 := by cases d <;> simp [discount,hp']
    refine le_trans (mul_le_mul_of_nonneg_left (ih j y w hw)
      (mul_nonneg hn (exp_pos _).le)) ?_
    unfold L
    rw [mul_assoc,← exp_add]
    refine le_trans (mul_le_of_le_one_left (exp_pos _).le hu) (exp_le_exp.mpr ?_)
    rw [Nat.cast_succ]
    linarith [mul_le_mul_of_nonneg_left (hs _ _ _ _ _ _ _ ha) hβ]

theorem dominates.all_times {N : ℕ} (hN : 0 < N) {r : ℝ}
    (h : dominates Q R p β N (exp (N*r)))
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hβ : 0 ≤ β) {K : ℝ}
    (hs : ∀ i x a j y s d, R i x a j y s d → s ≤ K) (n : ℕ) :
    dominates Q R p β n (exp (n*r+N*|β*K-r|)) := by
  have hd := (h.blocks (exp_pos _) (n/N)).combine (constant hp hp' hβ hs (n%N)) (exp_pos _)
  rw [Nat.div_add_mod,← exp_nat_mul,← exp_add] at hd
  intro i x v hv
  refine (hd i x v hv).trans (exp_le_exp.mpr ?_)
  have ha : (N:ℝ)*↑(n/N) + ↑(n%N) = n := by exact_mod_cast Nat.div_add_mod n N
  have hb : ((n%N:ℕ):ℝ) ≤ N := by exact_mod_cast (Nat.mod_lt n hN).le
  have hh := mul_le_mul_of_nonneg_left (le_abs_self (β*K-r)) (Nat.cast_nonneg (α:=ℝ) (n%N))
  linarith only [hh,mul_le_mul_of_nonneg_right hb (abs_nonneg (β*K-r)),congrArg (· * r) ha]

end RenewableSelfRevision.Soft

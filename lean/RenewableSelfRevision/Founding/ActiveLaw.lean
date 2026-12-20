import RenewableSelfRevision.Founding.Disintegrate
noncomputable section
namespace RenewableSelfRevision.Recovery.Tape.Desk
open Filter Set Topology Real RenewableSelfRevision.Learning RenewableSelfRevision.Formation MeasureTheory
open scoped ENNReal Classical
variable {i : Plant} {ε α τ : ℝ} {n : ℕ} (d : Desk i n ε α τ)
open RenewableSelfRevision.Ensemble RenewableSelfRevision.Sparse RenewableSelfRevision.Supply Matrix Finset
open Guard Outcome
variable (R : d.Cache → Bool → d.Ω → Path n) (D : ℝ)

variable (b u q : ℝ)
def allLive (j : ℕ) (s : Bool × d.Cache) :=
  (d.matchedAll.latchAt R D).primary b u q j (some s.2) s.1

def disabled (u : ℝ) (s : Bool × d.Cache) := if s.1 then u*d.gap R D s.2 else 0

theorem fall (j : ℕ) (stock : Bool) :
    (d.matchedAll.latchAt R D).primary b u q j none stock = b^j := by
  induction j generalizing stock with
  | zero => simp [Closure.primary]
  | succ j ih => rw [Closure.primary,ih,pow_succ']

/-- The extra contribution is conditional on service now and failure
of re-engagement, with passive service on every later demand. -/
theorem continuation_all (j : ℕ) :
    let T := d.operating R D
    let V := d.allLive R D b u q
    V (j+1) = slots T.K b u q *ᵥ V j + (b^j) • d.disabled R D u := by
  intro T V
  funext s
  rcases s with ⟨r,x⟩
  rw [Pi.add_apply,Pi.smul_apply,smul_eq_mul,slots_mul]
  cases r
  · simp only [V,allLive,disabled,Bool.false_eq_true,if_false,Closure.primary]
    ring
  simp only [V,allLive,disabled,if_true,Closure.primary]
  rw [d.disintegrate R D q x,d.fall,d.fall]
  unfold T
  ring

theorem through {b u q : ℝ} (hb : 0 < b) (hu : u ∈ Ioo (0:ℝ) 1) (hq : q ∈ Ioo (0:ℝ) 1)
    (j : ℕ) :
    ((slots (d.operating R D).K b u q)^j *ᵥ 1) ≤ d.allLive R D b u q j := by
  have hn : NN (d.operating R D).K := by
    intro x z
    exact div_nonneg (add_nonneg measureReal_nonneg measureReal_nonneg) (by norm_num)
  induction j with
  | zero => rw [pow_zero,one_mulVec];exact le_rfl
  | succ j ih =>
    rw [pow_succ',←mulVec_mulVec,d.continuation_all]
    apply (monotone_vec (slots_nn hn hb.le (Ioo_subset_Icc_self hu)
      (Ioo_subset_Icc_self hq)) ih).trans
    intro x
    refine le_add_of_nonneg_right (show 0 ≤ (b^j • d.disabled R D u) x from ?_)
    rw [Pi.smul_apply,smul_eq_mul]
    apply mul_nonneg (pow_nonneg hb.le _)
    unfold disabled
    split
    · exact mul_nonneg hu.1.le (div_nonneg (add_nonneg measureReal_nonneg
        measureReal_nonneg) (by norm_num))
    exact le_rfl

theorem operating_service {F γ b u q : ℝ} {s : Bool} {l : ℕ} {loss : d.Cache → ℝ}
    (A : d.Ready F γ s l loss)
    (hb : 0 < b) (hu : u ∈ Ioo (0:ℝ) 1) (hq : q ∈ Ioo (0:ℝ) 1)
    (hc : b < i.lower) (m : ℕ) :
    (d.usable A R D hb hu hq hc).returns m ≤
    (d.matchedAll.latchAt R D).cohort b u q (d.start F γ s l loss) m := by
  let T := d.usable A R D hb hu hq hc
  change Sparse.survival (slots T.K b u q) (atFull T.ν) m ≤ _
  rw [Sparse.survival,dotProduct,Fintype.sum_prod_type,Fintype.sum_bool]
  simp only [atFull,if_true,sum_const_zero,
    Bool.false_eq_true,if_false,zero_mul,add_zero]
  exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (d.through R D hb hu hq m (true,x))
    (T.init x)

end RenewableSelfRevision.Recovery.Tape.Desk


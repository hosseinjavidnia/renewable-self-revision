import RenewableSelfRevision.Supply.ModeStock

noncomputable section
namespace RenewableSelfRevision.Supply.Drive
open Finset Real Entry Entry.Graph Filter Topology Menu UnitLaw Matrix Sparse
open scoped Classical
variable {S E : Type} [Fintype E] [Fintype S] (D : Drive S E) {M : ℕ}

def contract (M : ℕ) (f : S → ℝ) (i : Site S M) := f i.1

def apply (M : ℕ) (i : Site S M) (u : Bool) (g : Site S M → ℝ) :=
  ∑ e, if D.legal i (u,e) then D.menu.p (u,e) * g (D.landing i (u,e)) else 0

def dry (M : ℕ) : Matrix (Site S M) (Site S M) ℝ :=
  of fun i j => ∑ e, D.paidEdge i (active i,e) j

theorem dry_nn (M : ℕ) : NN (D.dry M) :=
  fun i j => sum_nonneg fun e _ => (D.apparatus M).nn i (active i,e) j

theorem apply_eq (M : ℕ) (i : Site S M) (u : Bool) (g : Site S M → ℝ) :
    D.apply M i u g = ∑ e, ∑ j, D.paidEdge i (u,e) j * g j := by
  refine sum_congr rfl fun e _ => ?_
  by_cases h : D.legal i (u,e) <;> simp [paidEdge,h,ite_mul]

theorem dry_eq (M : ℕ) (g : Site S M → ℝ) (i : Site S M) :
    (D.dry M *ᵥ g) i = D.apply M i (active i) g := by
  rw [apply_eq]
  simp only [dry,mulVec,dotProduct,of_apply,sum_mul]
  rw [sum_comm]

theorem policy_step (M : ℕ) (i : Site S M) (σ : ℕ → Site S M → Bool) (n : ℕ) :
    (D.apparatus M).run 0 σ (n+1) i 1 =
      D.apply M i (σ n i) (fun j => (D.apparatus M).run 0 σ n j 1) := by
  rw [run,D.apply_eq,Fintype.sum_prod_type,Fintype.sum_bool]
  cases h : σ n i <;> simp only [menu,apparatus,ite_true,Bool.false_eq_true,
    ite_false,sum_const_zero,add_zero,zero_add,Bool.true_eq_false] <;> rfl

omit [Fintype S] in
theorem active_legal (i : Site S M) (e : E) :
    D.legal i (active i,e) ↔ D.src e = i.1 := by simp [legal,active]

omit [Fintype S] in
theorem grant (i : Site S M) (e : E) :
    (if active i then D.debit e else 0) = take i.2.val (D.signal e) := by
  have hh := offer_le (D.signal e)
  simp only [active,decide_eq_true_eq,take,debit]
  split <;> omega

omit [Fintype S] in
theorem weight (u : Bool) (e : E) :
    D.menu.p (u,e) = D.p e * D.b * (D.v/D.b) ^ (if u then D.debit e else 0) := by
  cases u
  · simp [menu]
  cases h : (D.signal e).1
  · simp [menu,full,score,debit,offer,h]
  simp [menu,full,score,debit,offer,h]
  have hb := D.blind
  field_simp

omit [Fintype S] in
theorem paid (i : Site S M) (e : E) :
    D.menu.p (active i,e) = D.p e * D.b * (D.v/D.b) ^ take i.2.val (D.signal e) := by
  rw [D.weight,D.grant i]

omit [Fintype S] in
theorem landing_active (i : Site S M) (e : E) :
    (D.landing i (active i,e)).2.val = after M i.2.val (D.signal e) := by
  simp [landing,after,refill,D.grant,add]

theorem policy_le (M : ℕ) (σ : ℕ → Site S M → Bool) (n : ℕ) (i : Site S M) :
    (D.apparatus M).run 0 σ n i 1 ≤ ((D.dry M ^ n) *ᵥ 1) i := by
  let r := D.v/D.b
  have hr : 1 < r := (one_lt_div D.blind).mpr D.useful
  have hp := one_pos.trans hr
  suffices hh : ∀ i j : Site S M, i.1 = j.1 → ∀ a b : ℕ, a ≤ b →
      a+i.2.val ≤ b+j.2.val → r^a * (D.apparatus M).run 0 σ n i 1 ≤
        r^b * ((D.dry M ^ n) *ᵥ 1) j by simpa using hh i i rfl 0 0 le_rfl le_rfl
  induction n with
  | zero =>
    intro i j _ a b h _
    simpa [run] using pow_le_pow_right₀ hr.le h
  | succ n ih =>
    intro i j hij a b hab hstock
    rw [D.policy_step,pow_succ',←mulVec_mulVec,D.dry_eq,apply,apply,mul_sum,mul_sum]
    refine sum_le_sum fun e _ => ?_
    have hnn : 0 ≤ ((D.dry M ^ n) *ᵥ (1:Site S M → ℝ)) (D.landing j (active j,e)) :=
      (monotone_vec (pow_nn (D.dry_nn M) n) (show (0:Site S M → ℝ) ≤ 1 from fun _ => zero_le_one)
        (D.landing j (active j,e))) |>.trans' (by simp)
    split
    next hu =>
      rw [if_pos ((D.active_legal ..).mpr (hu.1.trans hij))]
      let u := if σ n i then D.debit e else 0
      have ha : u ≤ take i.2.val (D.signal e) := by
        unfold u take debit
        split
        next hs => exact le_min ((offer_le _).trans (hu.2 hs)) le_rfl
        exact Nat.zero_le _
      obtain ⟨hl,hh⟩ := leads_step (M:=M) (B:=M) (t:=(D.signal e,false)) hab hstock le_rfl ha
      have hnext : a+u+(D.landing i (σ n i,e)).2.val ≤
          b+take j.2.val (D.signal e)+(D.landing j (active j,e)).2.val := by
        rw [D.landing_active]
        exact hh
      have hv := ih _ _ (by rfl) _ _ hl hnext
      rw [D.paid,D.weight]
      have ht := mul_le_mul_of_nonneg_left hv (mul_pos (D.pos e) D.blind).le
      simpa only [u,r,pow_add,mul_assoc,mul_comm,mul_left_comm] using ht
    rw [mul_zero]
    split
    · exact mul_nonneg (pow_pos hp _).le (mul_nonneg (D.menu.pos _).le hnn)
    simp

end RenewableSelfRevision.Supply.Drive

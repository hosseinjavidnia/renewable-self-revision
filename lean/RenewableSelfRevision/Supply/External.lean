import RenewableSelfRevision.Supply.Purging

noncomputable section
namespace RenewableSelfRevision.Supply.Drive
open Finset Real Entry Entry.Graph Filter Topology Menu UnitLaw Matrix Sparse
open scoped Classical
variable {S E : Type} [Fintype E] (D : Drive S E) {M : ℕ}

def draw (δ : ℝ) : ℕ → S → (List Tick → S → ℝ) → ℝ
  | 0,i,f => f [] i
  | n+1,i,f => ∑ e, if D.src e=i then D.p e *
      ((1-δ)*draw δ n (D.dst e) (fun w j => f ((D.signal e,false)::w) j) +
      δ*draw δ n (D.dst e) (fun w j => f ((D.signal e,true)::w) j)) else 0

def pay (n k : ℕ) := D.b^n * (D.v/D.b)^k

theorem pay_eq {n k : ℕ} (h : k ≤ n) : D.pay n k = D.b^(n-k)*D.v^k := by
  rw [pay,div_pow,←mul_div_assoc,mul_comm (D.b^n),mul_div_assoc,
      show D.b^n / D.b^k = D.b^(n-k) by rw [div_eq_iff (pow_ne_zero _ D.blind.ne'),
        ←pow_add,Nat.sub_add_cancel h],mul_comm]

theorem pay_mono (n : ℕ) {j k : ℕ} (h : j ≤ k) : D.pay n j ≤ D.pay n k :=
  mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ((one_lt_div D.blind).mpr D.useful).le h)
    (pow_pos D.blind n).le

theorem pay_pos (n k : ℕ) : 0 < D.pay n k :=
  mul_pos (pow_pos D.blind _) (pow_pos (div_pos D.powered D.blind) _)

variable {δ : ℝ} (hd : δ ∈ Set.Icc (0:ℝ) 1) {f g : List Tick → S → ℝ} {n : ℕ}

theorem draw_mul (δ : ℝ) (n : ℕ) (i : S) (a : ℝ) (f : List Tick → S → ℝ) :
    D.draw δ n i (fun w j => a*f w j) = a*D.draw δ n i f := by
  induction n generalizing i f with
  | zero => rfl
  | succ n ih =>
    rw [draw,draw,mul_sum]
    refine sum_congr rfl fun e _ => ?_
    split
    · rw [ih _ (fun w j => f ((D.signal e,false)::w) j),
        ih _ (fun w j => f ((D.signal e,true)::w) j)]
      ring
    simp

include hd in
theorem draw_le (i : S) (h : ∀ w, w.length = n → ∀ j, f w j ≤ g w j) :
    D.draw δ n i f ≤ D.draw δ n i g := by
  induction n generalizing i f g with
  | zero => exact h [] rfl i
  | succ n ih =>
    rw [draw,draw]
    refine sum_le_sum fun e _ => ?_
    split
    · apply mul_le_mul_of_nonneg_left _ (D.pos e).le
      exact add_le_add (mul_le_mul_of_nonneg_left (ih _ (fun w hw => h _ (by simp [hw])))
        (sub_nonneg.mpr hd.2)) (mul_le_mul_of_nonneg_left
          (ih _ (fun w hw => h _ (by simp [hw]))) hd.1)
    exact le_rfl

variable [Fintype S]

theorem flush_sum (M : ℕ) (i : Site S M) (g : Site S M → ℝ) :
    ((D.flush M δ hd).matrix *ᵥ g) i =
      ∑ e, if D.src e=i.1 then D.menu.p (active i,e) *
      ((1-δ)*g (D.landing i (active i,e)) + δ*g (clear M (D.dst e))) else 0 := by
  rw [D.flush_eq]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,D.dry_eq,apply,D.active_legal,
    mul_sum,←sum_add_distrib]
  refine sum_congr rfl fun e _ => ?_
  split
  · have hh : (D.landing i (active i,e)).1 = D.dst e := rfl
    rw [hh]
    ring
  simp

theorem expansion (M n : ℕ) (i : Site S M) (v : S → ℝ) :
    (((D.flush M δ hd).matrix ^ n) *ᵥ contract M v) i =
      D.draw δ n i.1 (fun w j => D.pay n (funded M i.2.val w) * v j) := by
  induction n generalizing i with
  | zero => simp [draw,pay,contract,funded]
  | succ n ih =>
    rw [pow_succ',←mulVec_mulVec,D.flush_sum,draw]
    refine sum_congr rfl fun e _ => ?_
    split
    · rw [ih,ih,D.paid]
      have he (f : Bool) (w : List Tick) :
          D.pay (n+1) (funded M i.2.val ((D.signal e,f)::w)) =
          D.b * (D.v / D.b)^take i.2.val (D.signal e) *
          D.pay n (funded M (if f then 0 else after M i.2.val (D.signal e)) w) := by
        rw [pay,pay,funded,pow_succ,pow_add]
        simp only [finishStep,after]
        ring
      have hh : (D.landing i (active i,e)).1 = D.dst e := rfl
      simp only [he,D.landing_active,hh,clear,Bool.false_eq_true,ite_false,ite_true,Fin.val_zero,
        mul_assoc]
      rw [D.draw_mul,D.draw_mul,D.draw_mul,D.draw_mul]
      ring
    rfl

end RenewableSelfRevision.Supply.Drive

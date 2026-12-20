import RenewableSelfRevision.GraphAudit.Payment
noncomputable section
namespace RenewableSelfRevision.GraphAudit
open Finset HistoricalFormation
open scoped Classical
variable {S : Type} [Fintype S] {R : S → S → Prop} {s r : S} {k : Rates} {E : ℕ}

def ready (E : ℕ) (a : State S) := a.active = univ ∧ a.installed = true ∧ a.stock = E

def curve (R : S → S → Prop) (s r : S) (k : Rates) (E : ℕ) : ℕ → State S → ℝ
  | 0, a => if ready E a then 1 else 0
  | n+1, a => if ready E a then 1 else
      (∑ j ∈ enabled R s r E a, weight k j * curve R s r k E n (move s a j))/total R s r k E a

variable (R s r k E) in
theorem interval (n : ℕ) (a : State S) :
    curve R s r k E n a ∈ Set.Icc (0:ℝ) 1 := by
  induction n generalizing a with
  | zero => rw [curve]; split <;> simp
  | succ n ih =>
    rw [curve]; split
    · simp
    constructor
    · exact div_nonneg (sum_nonneg fun j _ =>
        mul_nonneg (nonnegative k j) (ih _).1) (positive _ _ _ _ _ _).le
    rw [div_le_one (positive _ _ _ _ _ _)]
    refine le_trans (sum_le_sum (g:=weight k) ?_) (le_add_of_nonneg_left k.he.le)
    exact fun j _ => mul_le_of_le_one_right (nonnegative k _) (ih _).2

variable (R s r k E) in
theorem mono (a : State S) : Monotone (fun n => curve R s r k E n a) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n generalizing a with
  | zero =>
    simp only [curve]
    split
    · exact le_rfl
    rename_i h
    simpa only [curve,if_neg h] using (interval R s r k E 1 a).1
  | succ n ih =>
    conv_lhs => rw [curve]
    conv_rhs => rw [curve]
    split
    · exact le_rfl
    exact div_le_div_of_nonneg_right
      (sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (ih _) (nonnegative k j))
      (positive _ _ _ _ _ _).le

def mass (R : S → S → Prop) (s r : S) (k : Rates) (E : ℕ) (a : State S) :=
  ⨆ n, curve R s r k E n a

theorem limit (R : S → S → Prop) (s r : S) (k : Rates) (E : ℕ) (a : State S) :
    Filter.Tendsto (fun n => curve R s r k E n a) Filter.atTop (nhds (mass R s r k E a)) :=
  tendsto_atTop_ciSup (mono R s r k E a)
    ⟨1,by rintro _ ⟨n,rfl⟩; exact (interval _ _ _ _ _ _ _).2⟩

theorem le_mass (R : S → S → Prop) (s r : S) (k : Rates) (E n : ℕ) (a : State S) :
    curve R s r k E n a ≤ mass R s r k E a :=
  le_ciSup (f:=fun i => curve R s r k E i a)
    ⟨1,by rintro _ ⟨j,rfl⟩; exact (interval _ _ _ _ _ _ _).2⟩ n

theorem step {a : State S} {j : Tag S} (k : Rates) (n : ℕ) (h : j ∈ enabled R s r E a) :
    weight k j / cap k (Fintype.card S) * curve R s r k E n (move s a j) ≤
      curve R s r k E (n+1) a := by
  rw [div_mul_eq_mul_div]
  conv_rhs => rw [curve]
  have he := positive R s r k E a
  have hb := upper R s r k E a
  have hin := interval R s r k E n (move s a j)
  refine le_trans (div_le_div_of_nonneg_left (mul_nonneg (nonnegative k _) hin.1) he hb) ?_
  split
  · rw [div_le_one he]
    exact (mul_le_of_le_one_right (nonnegative k _) hin.2).trans
      ((single_le_sum (f:=weight k) (fun j _ => nonnegative k j) h).trans
        (le_add_of_nonneg_left k.he.le))
  exact div_le_div_of_nonneg_right
    (single_le_sum (fun j _ => mul_nonneg (nonnegative k j) (interval _ _ _ _ _ _ _).1) h) he.le

end RenewableSelfRevision.GraphAudit

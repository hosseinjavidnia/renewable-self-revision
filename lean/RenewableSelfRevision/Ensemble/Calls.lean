import RenewableSelfRevision.Ensemble.Uniformity

open Real Set Matrix Finset Filter Topology
open RenewableSelfRevision.Supply RenewableSelfRevision.Sparse RenewableSelfRevision.Ensemble.Profiles
noncomputable section
namespace RenewableSelfRevision.Ensemble.Machine

variable {S : Type*} [Fintype S] [DecidableEq S]
    {b u q l D : ℝ} (T : Machine S b u q l D)

def root := peak T.K T.ν

omit [DecidableEq S] in
theorem inlet : Law b u q T.root :=
  ⟨T.hb,T.hu,T.hq,T.hl.trans_le T.rates.1⟩

/-- On strings with no missed offers, every opportunity is used.
The fresh receipt count advances only on a marked return with
actual positive production. -/
def calls (test : ℕ → ℝ) : List Flag → ℕ → S → ℝ
  | [], j => fun _ => test j
  | a::w,j =>
    if a.1 then
      (T.K-T.J) *ᵥ calls test w j + T.J *ᵥ calls test w (j+a.2.toNat)
    else b • calls test w j

omit [DecidableEq S] in
theorem calls_mono {f g : ℕ → ℝ} (h : ∀ i, f i ≤ g i) (w : List Flag) (j : ℕ) :
    T.calls f w j ≤ T.calls g w j := by
  induction w generalizing j with
  | nil => exact fun _ => h j
  | cons a w ih =>
    rw [calls,calls]
    split
    · exact add_le_add (monotone_vec T.sub (ih _)) (monotone_vec T.marked (ih _))
    exact fun i => mul_le_mul_of_nonneg_left (ih _ i) T.hb.le

omit [DecidableEq S] in
theorem calls_zero (w : List Flag) (j : ℕ) : T.calls (fun _ => 0) w j = 0 := by
  induction w generalizing j with
  | nil => rfl
  | cons a w ih => simp [calls,ih]

omit [DecidableEq S] in
theorem calls_sub (f g : ℕ → ℝ) (w : List Flag) (j : ℕ) :
    T.calls (fun i => f i - g i) w j = T.calls f w j - T.calls g w j := by
  induction w generalizing j with
  | nil => rfl
  | cons a w ih =>
    rw [calls,calls,calls]
    split
    · simp only [ih,mulVec_sub];abel
    rw [ih,smul_sub]

theorem total (w : List Flag) (j : ℕ) :
    T.calls (fun _ => 1) w j = b^(w.length-offers w) • ((T.K^(offers w)) *ᵥ 1) := by
  induction w generalizing j with
  | nil => simp [calls,offers];rfl
  | cons a w ih =>
    obtain ⟨e,f⟩ := a
    cases e
    · rw [calls,if_neg (by simp),ih,smul_smul,←pow_succ']
      simp [offers,offer,show w.length+1-offers w=w.length-offers w+1 by
        have := offers_le w; omega]
    rw [calls,if_pos rfl,ih,ih,←Matrix.add_mulVec,sub_add_cancel,mulVec_smul]
    simp [offers,offer,add_comm 1,pow_succ',←mulVec_mulVec]

omit [DecidableEq S] in
theorem avg_sum {A : Type*} [Fintype A] (p q : ℝ) (n : ℕ) (f : A → List Flag → ℝ) :
    avg p q n (fun w => ∑ i, f i w) = ∑ i, avg p q n (f i) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    simp only [avg,ih (fun i w => f i (_::w)),mul_sum]
    rw [sum_comm]

omit [DecidableEq S] in
theorem avg_vec (p q : ℝ) (n : ℕ) (K : Matrix S S ℝ) (f : List Flag → S → ℝ) (i : S) :
    avg p q n (fun w => (K *ᵥ f w) i) = (K *ᵥ fun j => avg p q n (fun w => f w j)) i := by
  simp only [mulVec,dotProduct]
  rw [avg_sum p q n (fun j w => K i j * f w j)]
  simp only [avg_mul]

def charged (z : ℝ) : Matrix S S ℝ :=
  ((1-u)*b) • 1 + u • reduced T.K T.J ((1-z)*q)

theorem weighted (z c : ℝ) (n j : ℕ) :
    (fun i => avg u q n (fun w => T.calls (fun m => c*z^m) w j i)) =
      (c*z^j) • ((T.charged z)^n *ᵥ 1) := by
  induction n generalizing j with
  | zero => ext i; simp [avg,calls]
  | succ n ih =>
    ext i
    simp only [avg,calls,Fintype.sum_prod_type,Fintype.sum_bool,flag,coin,if_true,
      Bool.false_eq_true,if_false,Bool.toNat_true,Bool.toNat_false,add_zero,Pi.add_apply,
      Pi.smul_apply,smul_eq_mul,avg_add,avg_mul]
    rw [avg_vec,avg_vec,avg_vec,ih,ih]
    simp only [pow_succ',←mulVec_mulVec,charged,add_mulVec,smul_mulVec,
      one_mulVec,reduced,sub_mulVec,mulVec_smul,Pi.add_apply,Pi.smul_apply,
      Pi.sub_apply,smul_eq_mul]
    have he := congrFun (ih j) i
    simp only [Pi.smul_apply,smul_eq_mul,charged,reduced] at he
    rw [he]
    ring
end RenewableSelfRevision.Ensemble.Machine

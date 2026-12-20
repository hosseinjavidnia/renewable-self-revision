import RenewableSelfRevision.Supply.Weighted

noncomputable section
namespace RenewableSelfRevision.Supply
open Finset Matrix Relation Sparse Set
open scoped Classical
variable {S : Type*} [Fintype S] [DecidableEq S] {K : Matrix S S ℝ} {a : S → ℝ} {r : ℝ}

theorem eigen_power (he : K *ᵥ a = r • a) (n : ℕ) : (K^n) *ᵥ a = r^n • a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',←mulVec_mulVec,ih,mulVec_smul,he,smul_smul,pow_succ]

theorem irreducible_power [Nonempty S] (nn : NN K) (h : ∀ i j, reach K i j) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (i : S) (n : ℕ),
      c * rho K^n ≤ ((K^n) *ᵥ 1) i ∧ ((K^n) *ᵥ 1) i ≤ C * rho K^n := by
  obtain ⟨v,_,hp,_,he,_⟩ := irreducible nn h
  obtain ⟨x,hx,hx'⟩ := finite_ratio (fun _ => 1) hp
  obtain ⟨y,hy,hy'⟩ := finite_bound v
  refine ⟨(x*y)⁻¹,x*y,inv_pos.mpr (mul_pos hx hy),mul_pos hx hy,fun i n => ?_⟩
  have ul := monotone_vec (pow_nn nn n) (show 1 ≤ x • v from hx') i
  have ll := monotone_vec (pow_nn nn n) (show v ≤ y • (1 : S → ℝ) from
    fun j => by simpa using hy' j) i
  rw [mulVec_smul,eigen_power he] at ul
  rw [mulVec_smul,eigen_power he] at ll
  simp only [Pi.smul_apply,smul_eq_mul] at ul ll
  have hn := pow_nonneg (peak_nn K 1) n
  constructor
  · rw [inv_mul_le_iff₀ (mul_pos hx hy)]
    calc
      _ = rho K^n * 1 := (mul_one _).symm
      _ ≤ rho K^n * (x*v i) := mul_le_mul_of_nonneg_left (hx' i) hn
      _ = x * (rho K^n * v i) := mul_left_comm ..
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left ll hx.le
  · exact ul.trans ((mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hy' i) hn) hx.le).trans_eq (by ring))

abbrev Bin (M : ℕ) := Fin (M+1)
def deliver (M : ℕ) (i : Bin M) (a : Flag) : Bin M :=
  ⟨after M i.val a,Nat.lt_succ_of_le (min_le_left _ _)⟩

def turn (b u q v : ℝ) (i : ℕ) (a : Flag) :=
  flag u q a * (b^(1-take i a) * v^(take i a))

def stock (b u q v : ℝ) (M : ℕ) : Matrix (Bin M) (Bin M) ℝ :=
  of fun i j => ∑ a, if deliver M i a = j then turn b u q v i.val a else 0

theorem stock_mul (b u q v : ℝ) (M : ℕ) (x : Bin M → ℝ) (i : Bin M) :
    (stock b u q v M *ᵥ x) i = ∑ a, turn b u q v i.val a * x (deliver M i a) := by
  simp only [stock,of_apply,mulVec,dotProduct,sum_mul]
  rw [sum_comm]
  simp [ite_mul]

theorem take_le (i : ℕ) (a : Flag) : take i a ≤ 1 :=
  (min_le_right _ _).trans (offer_le a)

theorem scalar_step (b u q v : ℝ) (M i n : ℕ) :
    scalar b u q v M i (n+1) =
      ∑ a, turn b u q v i a * scalar b u q v M (after M i a) n := by
  simp only [scalar,served,avg,uses,turn,mul_assoc]
  refine sum_congr rfl fun a _ => congrArg (flag u q a * ·) ?_
  rw [←avg_mul,←avg_mul]
  refine avg_congr _ _ fun w hw => ?_
  have h := (uses_le (M:=M) (after M i a) w).trans ((offers_le _).trans hw.le)
  have ht := take_le i a
  rw [show n+1-(take i a + uses M (after M i a) w) =
    1-take i a + (n-uses M (after M i a) w) by omega,pow_add,pow_add]
  ring

theorem stock_eq (b u q v : ℝ) (M n : ℕ) (i : Bin M) :
    scalar b u q v M i.val n = ((stock b u q v M ^ n) *ᵥ 1) i := by
  induction n generalizing i with
  | zero => simp [scalar,served,avg,uses]
  | succ n ih =>
    rw [scalar_step,pow_succ',←mulVec_mulVec,stock_mul]
    exact sum_congr rfl fun a _ => congrArg (turn b u q v i.val a * ·) (ih (deliver M i a))

end RenewableSelfRevision.Supply

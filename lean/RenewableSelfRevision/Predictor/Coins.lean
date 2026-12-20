import RenewableSelfRevision.Predictor.Cue

noncomputable section
namespace RenewableSelfRevision.Predictor
open Filter Topology Set Real Finset
open scoped Classical
open RenewableSelfRevision.Learning

abbrev Bits (n : ℕ) := Fin n → Bool

def weight (p : ℝ) (x : Bool) := if x then p else 1-p
def bitValue (x : Bool) : ℝ := if x then 1 else 0
def frequency {n : ℕ} (x : Bits n) := (∑ i, bitValue (x i)) / n
def coins (n : ℕ) (p : ℝ) (x : Bits n) := ∏ i, weight p (x i)

variable {n : ℕ} {p z : ℝ}

theorem coins_law (n : ℕ) (hp : p ∈ Icc (0:ℝ) 1) : Law (coins n p) := by
  constructor
  · intro x
    exact prod_nonneg fun i _ => by
      unfold weight
      split
      · exact hp.1
      · exact sub_nonneg.mpr hp.2
  rw [show (∑ x, coins n p x) = ∏ _i : Fin n, ∑ j : Bool, weight p j from
    (Fintype.prod_sum (fun _i : Fin n => weight p)).symm]
  simp [weight]

def expectation {S : Type*} [Fintype S] (ν : S → ℝ) (f : S → ℝ) := ∑ x, ν x * f x

theorem expectation_bounds {S : Type*} [Fintype S] {ν : S → ℝ} (h : Law ν) {f : S → ℝ}
    (hf : ∀ i, f i ∈ Icc (0:ℝ) 1) : expectation ν f ∈ Icc (0:ℝ) 1 :=
  ⟨sum_nonneg fun i _ => mul_nonneg (h.nn _) (hf i).1,
    (sum_le_sum (fun i _ => mul_le_of_le_one_right (h.nn i) (hf i).2)).trans_eq h.sum⟩

theorem weight_mgf (hp : p ∈ Icc (0:ℝ) 1) (z : ℝ) :
    ∑ i, weight p i * exp (2*z*(bitValue i-p)) ≤ exp (z^2/2) := by
  have hh : |2*p-1| ≤ 1 := abs_le.mpr ⟨by linarith [hp.1],by linarith [hp.2]⟩
  have h := endpoint_hoeffding hh z
  simp only [Fintype.sum_bool,weight,bitValue,if_true,Bool.false_eq_true,if_false]
  convert h using 1
  ring_nf

theorem coins_mgf (hp : p ∈ Icc (0:ℝ) 1) (hn : 0 < n) (z : ℝ) :
    expectation (coins n p) (fun x => exp (2*z*n*(frequency x-p))) ≤ exp (n*(z^2/2)) := by
  let f := fun _i : Fin n => fun j => weight p j * exp (2*z*(bitValue j-p))
  have he (x : Bits n) : coins n p x * exp (2*z*n*(frequency x-p)) =
      ∏ i, f i (x i) := by
    rw [show 2*z*n*(frequency x-p) = ∑ i, 2*z*(bitValue (x i)-p) by
      rw [frequency,←mul_sum,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      have h : (0:ℝ) < n := by positivity
      field_simp]
    rw [Real.exp_sum,coins,←prod_mul_distrib]
  rw [expectation]
  simp only [he]
  rw [←Fintype.prod_sum f,Real.exp_nat_mul]
  have hh : 0 ≤ ∑ j : Bool, f ⟨0,hn⟩ j := by
    refine sum_nonneg fun j _ => mul_nonneg ?_ (exp_pos _).le
    unfold weight
    split
    · exact hp.1
    · exact sub_nonneg.mpr hp.2
  simpa [f] using pow_le_pow_left₀ hh (weight_mgf hp z) n


theorem coins_floor (hp : p ∈ Icc (0:ℝ) 1) (hn : 0 < n) {A r : ℝ} (ha : A ≤ 1) (hr : 0 ≤ r)
    {f : Bits n → ℝ} (hf : ∀ x, 0 ≤ f x)
    (hg : ∀ x, |frequency x-p| < r → A ≤ f x) :
    A - 2*exp (-(2*n*r^2)) ≤ expectation (coins n p) f := by
  let g := fun z : ℝ => fun x : Bits n => exp (2*z*n*(frequency x-p))
  let D := exp (2*(2*r)*n*r)
  have hd : 0 < D := exp_pos _
  have hb (x : Bits n) : A*D ≤ f x*D + g (2*r) x + g (-(2*r)) x := by
    have hu := mul_nonneg (hf x) hd.le
    by_cases h : |frequency x-p| < r
    · exact le_add_of_le_of_nonneg (le_add_of_le_of_nonneg
        (mul_le_mul_of_nonneg_right (hg x h) hd.le) (exp_pos _).le) (exp_pos _).le
    have hm := mul_nonneg (show (0:ℝ) ≤ 2*(2*r) by positivity) (Nat.cast_nonneg (α:=ℝ) n)
    refine (mul_le_of_le_one_left hd.le ha).trans ?_
    rcases le_abs.mp (le_of_not_gt h) with h | h
    · exact le_add_of_le_of_nonneg (le_add_of_nonneg_of_le hu
        (exp_le_exp.mpr (mul_le_mul_of_nonneg_left h hm))) (exp_pos _).le
    exact le_add_of_nonneg_of_le (add_nonneg hu (exp_pos _).le)
      (exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_left h hm]))
  have hl := coins_law n hp
  have hh := sum_le_sum (s:=Finset.univ) fun x _ => mul_le_mul_of_nonneg_left (hb x) (hl.nn x)
  simp only [mul_add,←mul_assoc,sum_add_distrib,←sum_mul,hl.sum,one_mul] at hh
  have hs : A*D ≤ expectation (coins n p) f*D + exp (n*((2*r)^2/2)) +
      exp (n*((-(2*r))^2/2)) :=
    hh.trans (add_le_add (add_le_add le_rfl (coins_mgf hp hn _)) (coins_mgf hp hn _))
  rw [neg_sq] at hs
  have he : exp (n*((2*r)^2/2)) = exp (-(2*n*r^2))*D := by
    rw [show D = exp (2*(2*r)*n*r) from rfl,←exp_add]
    congr 1
    ring
  rw [he] at hs
  exact le_of_mul_le_mul_right (by linarith) hd

theorem fixed_coins_floor (hp : p ∈ Icc (0:ℝ) 1) (hn : 0 < n) {A η J : ℝ}
    (ha : A ≤ 1) (hη : η ∈ Ioc (0:ℝ) 1) (hj : 1 ≤ J) {f : Bits n → ℝ}
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, |frequency x-p| ≤ fixedRadius η J n → A ≤ f x) :
    A - η ≤ expectation (coins n p) f := by
  refine le_trans ?_ (coins_floor hp hn ha (sqrt_nonneg _) hf (fun x hx => hg x hx.le))
  have hh := hη.1
  have h : 0 < J := by linarith
  have hl : 0 ≤ log (2*J/η) := log_nonneg ((le_div_iff₀ hh).mpr (by linarith [hη.2]))
  rw [sq_sqrt (by positivity),mul_div_cancel₀ _ (by positivity),exp_neg,exp_log (by positivity)]
  have he : 2*(2*J/η)⁻¹ = η/J := by field_simp
  rw [he]
  exact sub_le_sub le_rfl (div_le_self hh.le hj)

end RenewableSelfRevision.Predictor



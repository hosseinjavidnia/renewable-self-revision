import RenewableSelfRevision.Hardware.Shunt
import RenewableSelfRevision.Learning.Hazard

open Real
noncomputable section
namespace RenewableSelfRevision.Hardware.Shunt

/-- Independent Poisson clocks merged on one time line. The factor
Tⁿ / n! is the time volume of n ordered rings of any fixed type sequence. -/
def term (a b c t : ℝ) (h W w n : ℕ) :=
  t^n / n.factorial * live a b c h W n 0 0 w

def survival (a b c t : ℝ) (h W w : ℕ) :=
  exp (-((a+b+c)*t)) * ∑' n, term a b c t h W w n

variable {a b c t : ℝ} {h : ℕ}

theorem series (a t : ℝ) :
    HasSum (fun n : ℕ => t^n / n.factorial * a^n) (exp (a*t)) := by
  rw [exp_eq_exp_ℝ]
  exact (NormedSpace.expSeries_div_hasSum_exp ℝ (a*t)).congr_fun fun n => by
    rw [mul_pow]; ring

theorem finite (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (ht : 0 ≤ t) (h W w : ℕ) :
    Summable (term a b c t h W w) := by
  refine Summable.of_nonneg_of_le ?_ ?_ (series (a+b+c) t).summable
  · intro n
    exact mul_nonneg (by positivity) (bounds ha hb hc ..).1
  intro n
  exact mul_le_mul_of_nonneg_left (bounds ha hb hc ..).2 (by positivity)

theorem no_repair (a c t : ℝ) (h W w : ℕ) :
    survival a 0 c t h W w = exp (-(a*t)) := by
  simp only [survival, term, severed, (series c t).tsum_eq, ←exp_add]
  ring_nf

theorem no_work (a b t : ℝ) (h W : ℕ) :
    survival a b 0 t h W 0 = exp (-(a*t)) := by
  simp only [survival, term, empty, (series b t).tsum_eq, ←exp_add]
  ring_nf

def chance (b t : ℝ) := ∫ u in (0:ℝ)..t, 1-exp (-(b*u))

theorem chance_eq (hb : 0 < b) (t : ℝ) :
    chance b t = t - (1-exp (-(b*t)))/b := by
  let f (u : ℝ) := u + (1/b)*exp (-(b*u))
  have hd : ∀ u, HasDerivAt f (1 - exp (-(b*u))) u := by
    intro u
    convert (hasDerivAt_id u).add
      ((((hasDerivAt_id u).const_mul b).neg.exp).const_mul (1/b)) using 1
    simp only [id_eq, Pi.neg_apply]
    field_simp
    ring
  have he : chance b t = f t - f 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u)
      ((show Continuous fun u => 1-exp (-(b*u)) by fun_prop).intervalIntegrable _ _)
  rw [he]
  simp only [f, mul_zero, neg_zero, exp_zero]
  ring

theorem chance_pos (hb : 0 < b) (ht : 0 < t) : 0 < chance b t := by
  rw [chance_eq hb, sub_pos, div_lt_iff₀ hb]
  linarith [add_one_lt_exp (show -(b*t) ≠ 0 by exact neg_ne_zero.mpr (mul_pos hb ht).ne')]

theorem single_series (a : ℝ) (hb : 0 < b) (t : ℝ) (hh : 0 < h) (W : ℕ) :
    HasSum (fun n => term a b 0 t h W 1 n - term a b 0 t h W 0 n)
      (exp (b*t)*a*chance b t) := by
  rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one]
  have z : term a b 0 t h W 1 0 - term a b 0 t h W 0 0 = 0 := by simp [term,live]
  rw [z,sub_zero]
  have hs := (hasSum_nat_add_iff' 1).mpr (series b t)
  simp only [Finset.sum_range_one,Nat.factorial_zero,Nat.cast_one,pow_zero,div_one,mul_one] at hs
  have hu := ((series b t).mul_left (a*t)).sub (hs.mul_left (a/b))
  rw [show exp (b*t)*a*chance b t = a*t*exp (b*t) - a/b*(exp (b*t)-1) by
    rw [chance_eq hb,exp_neg]
    field_simp]
  refine hu.congr_fun fun n => ?_
  rw [term,term,← mul_sub,single a b hh,Nat.factorial_succ]
  push_cast
  field_simp
  ring


theorem difference (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (ht : 0 ≤ t) (h W : ℕ) :
    survival a b c t h W 1 - survival a b c t h W 0 = exp (-((a+b+c)*t)) *
      ∑' n, (term a b c t h W 1 n - term a b c t h W 0 n) := by
  rw [survival,survival,← mul_sub, (finite ha hb hc ht h W 1).tsum_sub
    (finite ha hb hc ht h W 0)]

def gain (a b t : ℝ) := exp (-(a*t))*a*chance b t

theorem exact_gain (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) (hh : 0 < h) (W : ℕ) :
    survival a b 0 t h W 1 - survival a b 0 t h W 0 = gain a b t ∧
    0 < gain a b t := by
  rw [difference ha.le hb.le le_rfl ht.le, (single_series a hb t hh W).tsum_eq, gain]
  constructor
  · rw [← mul_assoc, ← mul_assoc,←exp_add, show -((a+b+0)*t)+b*t = -(a*t) by ring]
  exact mul_pos (mul_pos (exp_pos _) ha) (chance_pos hb ht)

theorem strict_gain (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c) (ht : 0 < t) (hh : 0 < h)
    (W : ℕ) :
    0 < exp (-(c*t))*gain a b t ∧ exp (-(c*t))*gain a b t ≤
      survival a b c t h W 1 - survival a b c t h W 0 := by
  have he := exact_gain ha hb ht hh W
  refine ⟨mul_pos (exp_pos _) he.2,?_⟩
  rw [←he.1,difference ha.le hb.le le_rfl ht.le,difference ha.le hb.le hc ht.le,
    ← mul_assoc,←exp_add,show -(c*t)+-((a+b+0)*t) = -((a+b+c)*t) by ring]
  refine mul_le_mul_of_nonneg_left (Summable.tsum_le_tsum ?_ (single_series a hb t hh W).summable
    ((finite ha.le hb.le hc ht.le h W 1).sub (finite ha.le hb.le hc ht.le h W 0))) (exp_pos _).le
  intro n
  unfold term
  rw [← mul_sub, ← mul_sub]
  exact mul_le_mul_of_nonneg_left (no_input_lower ha.le hb.le hc h W n 0 le_rfl (by decide))
    (by positivity)

theorem baseline (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h W n r d w : ℕ) : (b+c)^n ≤ live a b c h W n r d w := by
  induction n generalizing r d w with
  | zero => simp [live]
  | succ n ih =>
    rw [live,pow_succ',add_mul]
    refine add_le_add (le_add_of_nonneg_of_le (mul_nonneg ha ?_)
      (mul_le_mul_of_nonneg_left ?_ hb)) (mul_le_mul_of_nonneg_left (ih ..) hc)
    · split <;> [exact (bounds ha hb hc ..).1; exact le_rfl]
    split <;> exact ih ..

/-- With actual supply the shunt and permanent severing are distinct
interventions. Input, repair, damage gives a strict witness already at ring 3. -/
theorem sever_stronger (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (ht : 0 < t) (hh : 0 < h)
    {W : ℕ} (hw : 0 < W) :
    survival a 0 c t h W 0 < survival a b c t h W 0 := by
  have hl : (b+c)^1 < live a b c h W 1 1 0 0 := by simp [live]; linarith
  have h2 : (b+c)^2 < live a b c h W 2 0 0 1 := by
    rw [live, pow_succ' _ 1,add_mul, if_neg (by decide), if_pos ⟨by omega, by decide⟩,
      zero_add,mul_zero,zero_add]
    exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hl hb)
      (mul_le_mul_of_nonneg_left (baseline ha.le hb.le hc.le ..) hc.le)
  have h3 : (b+c)^3 < live a b c h W 3 0 0 0 := by
    rw [live,pow_succ' _ 2, add_mul, if_neg (by decide), if_neg (by simp),mul_zero,zero_add,
      zero_add,min_eq_right hw]
    exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left (baseline ha.le hb.le hc.le ..) hb.le)
      (mul_lt_mul_of_pos_left h2 hc)
  rw [no_repair, survival, show exp (-(a*t)) = exp (-((a+b+c)*t))*exp ((b+c)*t) by
    rw [←exp_add]; congr 1;ring,←(series (b+c) t).tsum_eq]
  refine mul_lt_mul_of_pos_left (Summable.tsum_lt_tsum (i := 3) ?_ ?_ (series (b+c) t).summable
    (finite ha.le hb.le hc.le ht.le h W 0)) (exp_pos _)
  · intro n
    exact mul_le_mul_of_nonneg_left (baseline ha.le hb.le hc.le ..) (by positivity)
  exact mul_lt_mul_of_pos_left h3 (by positivity)

end RenewableSelfRevision.Hardware.Shunt

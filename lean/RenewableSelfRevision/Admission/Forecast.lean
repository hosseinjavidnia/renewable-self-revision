import RenewableSelfRevision.Admission.Pacing
noncomputable section
namespace RenewableSelfRevision.Admission
open RenewableSelfRevision.Predictor RenewableSelfRevision.Learning Set Real Filter Topology
open scoped Classical
variable (P : Plan)

/-- Low and high foreground exposure, shielded high exposure, installation
alone, and the probability of completing the post-evaluation work. -/
abbrev Param := Fin 5 → ℝ
def reference (b : ℝ) : Param :=
  ![coupon 1 lowRate, coupon 1 highRate, coupon 1 (highRate/10), coupon 1 (1/5), b]

def rates (v : Param) (i : Fin 5) := inverseRate 1 (v i)
def factor (v : Param) := rates v 2 / rates v 1
def charge (v : Param) := rates v 3

def late (v : Param) (k d : ℝ) :=
  calm k (d-epoch P) * shield k (2-d) (1/10) (factor v) (charge v)

def forecast (x : Bits P.n) (v : Param) (k : ℝ) :=
  expectation (coins P.n (coupon P.t k)) fun y =>
    expectation (coins P.n (coupon P.t k)) fun z =>
      if P.decision x y z then late P v k P.d else calm k (2-epoch P)

def belief (p : ℝ) (v : Param) :=
  p*calm (rates v 1) (epoch P) /
    mix p (calm (rates v 0) (epoch P)) (calm (rates v 1) (epoch P))

def noneLeft (p : ℝ) (v : Param) :=
  mix (belief P p v) (calm (rates v 0) (2-epoch P)) (calm (rates v 1) (2-epoch P))

def estimate (x : Bits P.n) (p : ℝ) (v : Param) :=
  v 4 * mix (belief P p v) (forecast P x v (rates v 0)) (forecast P x v (rates v 1))
    + (1-v 4)*noneLeft P p v

def compare (p : ℝ) (v : Param) :=
  max (noneLeft P p v) (mix (belief P p v)
    (late P v (rates v 0) (epoch P)) (late P v (rates v 1) (epoch P)))

theorem reference_bits {b : ℝ} (hb : b ∈ Icc (0:ℝ) 1) (i : Fin 5) :
    reference b i ∈ Icc (0:ℝ) 1 := by
  fin_cases i
  · exact Ioo_subset_Icc_self (coupon_range zero_lt_one (show 0 < lowRate by norm_num [lowRate]))
  · exact Ioo_subset_Icc_self (coupon_range zero_lt_one (show 0 < highRate by norm_num [highRate]))
  · exact Ioo_subset_Icc_self (coupon_range zero_lt_one
      (show 0 < highRate/10 by norm_num [highRate]))
  · exact Ioo_subset_Icc_self (coupon_range zero_lt_one (show (0:ℝ) < 1/5 by norm_num))
  · exact hb

theorem ref_special (b : ℝ) :
    rates (reference b) 0 = lowRate ∧ rates (reference b) 1 = highRate ∧
    factor (reference b) = 1/10 ∧ charge (reference b) = 1/5 := by
  have h2 : reference b 2 = coupon 1 (highRate/10) := rfl
  have h3 : reference b 3 = coupon 1 (1/5) := rfl
  have h0 : reference b 0 = coupon 1 lowRate := rfl
  have h1 : reference b 1 = coupon 1 highRate := rfl
  norm_num [rates,charge,factor,h0,h1,h2,h3,inverse_exact zero_lt_one,highRate]

theorem fixed_rule (x : Bits P.n) (p b : ℝ) :
    estimate P x p (reference b) = actual P x p b ∧
    compare P p (reference b) = direct p (epoch P) := by
  obtain ⟨hl,hh,hf,hg⟩ := ref_special b
  simp only [estimate,actual,compare,noneLeft,direct,conditionalTest,forecast,afterTest,
    afterBranch,late,remaining,belief,shifted,survived,hl,hh,hf,hg]
  exact ⟨rfl,trivial⟩

theorem rates_at (b : ℝ) (i : Fin 5) (hi : i ≠ 4) :
    ContinuousAt (fun v => rates v i) (reference b) := by
  have hn : 1 - reference b i ≠ 0 := by
    fin_cases i <;> first | contradiction | simp [reference,coupon]
  unfold rates inverseRate
  simp only [div_one]
  have hc : ContinuousAt (fun v : Param => 1-v i) (reference b) := continuousAt_const.sub (continuous_apply i).continuousAt
  exact (hc.log hn).neg

theorem physical_at (b : ℝ) :
    ContinuousAt factor (reference b) ∧ ContinuousAt charge (reference b) := by
  have hh : rates (reference b) 1 ≠ 0 := by
    rw [(ref_special b).2.1];norm_num [highRate]
  exact ⟨(rates_at b 2 (by decide)).div (rates_at b 1 (by decide)) hh,rates_at b 3 (by decide)⟩

theorem late_at {b : ℝ} {k : Param → ℝ} (hk : ContinuousAt k (reference b)) (d : ℝ) :
    ContinuousAt (fun v => late P v (k v) d) (reference b) := by
  obtain ⟨hf,hg⟩ := physical_at b
  unfold late calm shield
  fun_prop

theorem sum_at {I : Type*} [Fintype I] {x : Param} {f : I → Param → ℝ}
    (h : ∀ i, ContinuousAt (f i) x) :
    ContinuousAt (fun v => ∑ i, f i v) x :=
  tendsto_finset_sum _ (fun i _ => h i)

theorem product_at {I : Type*} [Fintype I] {x : Param} {f : I → Param → ℝ}
    (h : ∀ i, ContinuousAt (f i) x) :
    ContinuousAt (fun v => ∏ i, f i v) x :=
  tendsto_finset_prod _ (fun i _ => h i)

theorem forecast_at (x : Bits P.n) {b : ℝ} {k : Param → ℝ}
    (hk : ContinuousAt k (reference b)) :
    ContinuousAt (fun v => forecast P x v (k v)) (reference b) := by
  have hc (z : Bits P.n) :
      ContinuousAt (fun v => coins P.n (coupon P.t (k v)) z) (reference b) := by
    unfold coins
    apply product_at
    intro i
    simp only [weight,coupon]
    split <;> fun_prop
  unfold forecast expectation
  apply sum_at
  intro y
  apply (hc y).mul
  apply sum_at
  intro z
  apply (hc z).mul
  by_cases h : P.decision x y z
  · simp only [h, if_true]
    exact late_at P hk _
  simp only [h,if_false,calm]
  fun_prop

end RenewableSelfRevision.Admission

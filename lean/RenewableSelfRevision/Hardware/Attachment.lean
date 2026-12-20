import RenewableSelfRevision.Formation.Assembly

open Real Set RenewableSelfRevision.Formation RenewableSelfRevision.Learning
noncomputable section
namespace RenewableSelfRevision.Hardware

/-- At least one admissible type; A l₀₊ bounds the total arrival rate.
B denotes the total remaining rate. -/
theorem first_contact {l k B A t : ℝ} (hl : 0 < l) (hk : l ≤ k) (hb : 0 ≤ B)
    (hu : k+B ≤ A) (ht : 0 < t) :
    0 < l*(1-exp (-(l*t)))/A ∧ l*(1-exp (-(l*t)))/A ≤ repair k B t := by
  have hp := hl.trans_le hk
  have hh := add_pos_of_pos_of_nonneg hp hb
  have ha := hh.trans_le hu
  have he := sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos hl ht)))
  refine ⟨by positivity,?_⟩
  rw [repair_eq _ _ _ hh, mul_div_right_comm]
  refine mul_le_mul (div_le_div₀ hp.le hk hh hu) ?_ he.le (by positivity)
  exact sub_le_sub_left (exp_le_exp.mpr (neg_le_neg (by gcongr; linarith))) _

theorem private_bit {k t : ℝ} (hk : 0 < k) (ht : 0 < t) :
    0 < repair k k t ∧ repair k k t + repair k k t + exp (-((k+k)*t)) = 1 ∧
    repair k k t/(repair k k t + repair k k t) = 1/2 := by
  have h := (first_contact hk le_rfl hk.le (le_refl (k+k)) ht)
  have he := h.1.trans_le h.2
  refine ⟨he,?_,by rw [←two_mul];field_simp⟩
  rw [repair_eq _ _ _ (by positivity)]
  field_simp
  ring

/-- Relative rate calculation before the first copy error.
The waiting-time term is paid for every required specification. -/
theorem attach {k R B l₀ t a : ℝ} (hk : 0 < k) (hr : 0 ≤ R) (hl : l₀ ≤ k+R)
    (ht : 0 ≤ t) (h : R ≤ k * ((a-1)*exp (-B))) :
    1-((a-1)*exp (-B)+exp (-(l₀*t))) ≤ repair k R t := by
  have he := add_pos_of_pos_of_nonneg hk hr
  have hn := nonneg_of_mul_nonneg_right (hr.trans h) hk
  have hh : R/(k+R) ≤ (a-1)*exp (-B) := by
    rw [div_le_iff₀ he,mul_comm _ (k+R)]
    exact h.trans (mul_le_mul_of_nonneg_right (by linarith) hn)
  have hs : k/(k+R) + R/(k+R) = 1 := by rw [←add_div,div_self he.ne']
  have hu : k/(k+R) ≤ 1 := (div_le_one he).mpr (by linarith)
  rw [repair_eq _ _ _ he]
  linarith [mul_le_of_le_one_left (exp_pos (-((k+R)*t))).le hu,
    exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hl ht))]

theorem odds {k : ℝ} (hk : 0 < k) (a : ℝ) (B : ℝ) :
    (a-1)*k/(k*exp B) = (a-1)*exp (-B) := by
  rw [exp_neg]
  field_simp

/-- p and q are masses of intact prefixes before and after the
template is completed. Dependencies between the specifications are allowed. -/
theorem layout (p q : ℕ → ℝ) {r ε : ℝ} {D N d n : ℕ}
    (hr : r ∈ Icc (0:ℝ) 1) (he : 0 ≤ ε) (hd : d ≤ D) (hn : n ≤ N)
    (h0 : p 0 = 1) (h1 : ∀ i < d, r*p i ≤ p (i+1)) (hcut : p d = q 0)
    (hs : ∀ i < n, q i ≤ q 0) (h2 : ∀ i < n, (1-ε)*q i ≤ q (i+1)) (hq : 0 ≤ q n) :
    r^D * max 0 (1-(N:ℝ)*ε) ≤ q n := by
  have hl := (pow_le_pow_of_le_one hr.1 hr.2 hd).trans
    ((layer p d hr.1 h0 h1).trans_eq hcut)
  have hh := first_error q n he hs h2
  rcases le_total (1-(N:ℝ)*ε) 0 with hz|hz
  · simpa [max_eq_left hz] using hq
  rw [max_eq_right hz,mul_comm]
  exact (mul_le_mul (sub_le_sub_left (by gcongr) _) hl
    (pow_nonneg hr.1 D) (hz.trans (sub_le_sub_left (by gcongr) _))).trans hh

theorem erosion (p : ℕ → ℝ) {r : ℝ} (n : ℕ)
    (hr : 0 ≤ r) (h0 : p 0 ≤ 1) (h1 : ∀ i < n, p (i+1) ≤ r*p i) :
    p n ≤ r^n := by
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [pow_succ']
    exact (h1 _ (by omega)).trans (mul_le_mul_of_nonneg_left (ih (fun i hi => h1 i (by omega))) hr)

end RenewableSelfRevision.Hardware


namespace RenewableSelfRevision.Hardware

/-- h is the repeated contact count, c the discrimination per contact,
l the active rate. -/
theorem reliable {c l t a : ℝ} {h N : ℕ} (hc : 0 < c) (hl : 0 < l)
    (hn : 0 < N)
    (hb : log (4*N*max 1 (a-1))/c ≤ h) (ht : log (4*N)/l ≤ t) :
    (N:ℝ)*((a-1)*exp (-(c*h))+exp (-(l*t))) ≤ 1/2 := by
  have hn' : (0:ℝ) < N := by exact_mod_cast hn
  have hm := lt_of_lt_of_le zero_lt_one (le_max_left (1:ℝ) (a-1))
  have hh : exp (-(c*h)) ≤ (4*N*max 1 (a-1))⁻¹ := by
    rw [exp_neg, inv_le_inv₀ (exp_pos _) (by positivity),←log_le_iff_le_exp (by positivity),mul_comm c]
    exact (div_le_iff₀ hc).mp hb
  have ht' : exp (-(l*t)) ≤ (4*(N:ℝ))⁻¹ := by
    rw [exp_neg, inv_le_inv₀ (exp_pos _) (by positivity),←log_le_iff_le_exp (by positivity),mul_comm l]
    exact (div_le_iff₀ hl).mp ht
  have he := mul_le_mul (le_max_right 1 (a-1)) hh (exp_pos _).le hm.le
  calc
    _ ≤ (N:ℝ) * (max 1 (a-1) * (4*N*max 1 (a-1))⁻¹ + (4*(N:ℝ))⁻¹) :=
      mul_le_mul_of_nonneg_left (add_le_add he ht') hn'.le
    _ = _ := by field_simp;ring

theorem scaling {D S : ℕ} {a c l : ℝ} (hd : 0 < D) (hs : 0 < S)
    (hc : 0 < c) (hl : 0 < l) :
    let M := (4*D:ℝ)*max 1 (a-1)
    let H := ⌈log (4*(D*S:ℕ)*max 1 (a-1))/c⌉₊
    let T := log (4*(D*S:ℕ))/l
    (H:ℝ) ≤ (1+(1+log M)/c)*(1+log S) ∧
    T ≤ ((1+log (4*D))/l)*(1+log S) := by
  intro M H T
  have hD : 1 ≤ (D:ℝ) := by exact_mod_cast hd
  have hS : 1 ≤ (S:ℝ) := by exact_mod_cast hs
  have hD' : 1 ≤ (4:ℝ)*D := by linarith
  have hM : 1 ≤ M := one_le_mul_of_one_le_of_one_le hD' (le_max_left ..)
  have he := Nat.ceil_lt_add_one (div_nonneg (log_nonneg (one_le_mul_of_one_le_of_one_le hM hS)) hc.le)
  rw [log_mul (by linarith : M ≠ 0) (by linarith : (S:ℝ) ≠ 0)] at he
  constructor
  · have hh : H = ⌈log (M*S)/c⌉₊ := by unfold H M;push_cast;ring_nf
    rw [hh,log_mul (by linarith : M ≠ 0) (by linarith : (S:ℝ) ≠ 0)]
    refine he.le.trans ?_
    field_simp
    nlinarith [log_nonneg hS, mul_nonneg (log_nonneg hM) (log_nonneg hS)]
  unfold T
  rw [Nat.cast_mul,←mul_assoc,log_mul (by linarith : (4:ℝ)*D ≠ 0) (by linarith : (S:ℝ) ≠ 0)]
  field_simp
  nlinarith [mul_nonneg (log_nonneg hD') (log_nonneg hS)]

end RenewableSelfRevision.Hardware

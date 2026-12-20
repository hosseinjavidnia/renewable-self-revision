import RenewableSelfRevision.Certificates.Returns

/-!
A finite-time upper bound retaining *all* legal spill histories.
Multiplying once by q at each spill gives the same entropy bound as
the insertion argument, without an enumeration of insertion positions.
-/
noncomputable section
namespace RenewableSelfRevision.Certificates
open Finset RenewableSelfRevision.Triangle RenewableSelfRevision.Triangle.Act Real
open scoped Classical

variable {b t M : ℕ} {x q : ℝ}

theorem tilt_step (C : Cert b 0) (hq : 0 ≤ q) (s : State) (hs : Valid b s) :
    kernel b q C.v s ≤ (C.u + q/2) * C.v s := by
  have pos := C.vpos _ hs
  have hL : single b q C.v s addL ≤ single b 0 C.v s addL + q*C.v s := by
    rcases s with ⟨_|i,j⟩
    · simp [single,Valid,step,spill,show j ≤ b by unfold Valid at hs; simp at hs; omega]
    · simp [single,spill,mul_nonneg hq pos.le]
  have hR : single b q C.v s addR ≤ single b 0 C.v s addR + q*C.v s := by
    rcases s with ⟨i,_|j⟩
    · simp [single,Valid,step,spill,show i ≤ b by unfold Valid at hs; simp at hs; omega]
    · simp [single,spill,mul_nonneg hq pos.le]
  have h := C.upper s hs
  rw [kernel_four] at h ⊢
  have l : single b q C.v s takeL = single b 0 C.v s takeL := by simp [single,spill]
  have r : single b q C.v s takeR = single b 0 C.v s takeR := by simp [single,spill]
  rw [l,r]
  linarith only [hL,hR,h]

theorem spill_cap {w : List Act} (h : w ∈ band b false t x) :
    lost full w ≤ b+⌊x⌋₊ := by
  have h' := (tsub_le_iff_right.mpr ((band_loss h).trans_eq (add_comm _ _)))
  have ge : 0 ≤ x := (abs_nonneg _).trans (mem_filter.mp h).2
  have e : ((lost full w - b : ℕ) : ℝ) ≤ x := by
    by_cases hw : b ≤ lost full w
    · rw [Nat.cast_sub hw]
      exact h'
    · simpa [Nat.sub_eq_zero_of_le (le_of_not_ge hw)] using ge
  have := Nat.le_floor e
  omega

theorem weighted (C : Cert b 0) (hq : 0 < q) (hq1 : q ≤ 1) (t : ℕ) (x : ℝ) :
    mass (band b false t x) t * q^(b+⌊x⌋₊) ≤ C.A * (C.u+q/2)^t := by
  have hu := C.u_pos
  have r := volume_upper hq.le (by positivity : 0 ≤ C.u+q/2)
    (tilt_step C hq.le) t full (full_valid b)
  have bd : (↑(band b false t x).card:ℝ) * (q^(b+⌊x⌋₊) * C.c) ≤
      (4*(C.u+q/2))^t * C.v full := by
    refine le_trans ?_ r
    unfold volume
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (band_live b t false x)
      (fun w hw _ => mul_nonneg (pow_nonneg hq.le _) (C.vpos _ (terminal_valid
        ((live_mem ..).mp hw).2)).le))
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun w hw => ?_
    have ht := terminal_valid ((live_mem ..).mp (band_live b t false x hw)).2
    exact mul_le_mul (pow_le_pow_of_le_one hq.le hq1 (spill_cap hw)) (C.floor _ ht)
      C.c_pos.le (pow_nonneg hq.le _)
  rw [mul_pow] at bd
  unfold mass Cert.A alpha
  have hc := C.c_pos
  field_simp
  rw [show C.u+q/2 = (C.u*2+q)/2 by ring] at bd
  linarith only [bd]

def correction (M t : ℕ) := (M:ℝ)*(1+log ((t:ℝ)/M))

theorem tilt_entropy {u : ℝ} (hu : 1/2 ≤ u) (hM : 0 < M) (ht : M < t) :
    (u+((M:ℝ)/t)/2)^t / ((M:ℝ)/t)^M ≤ u^t * exp (correction M t) := by
  have ht0 : 0 < t := hM.trans ht
  have hu0 : 0 < u := by linarith
  have step : u + ((M:ℝ)/t)/2 ≤ u * exp ((M:ℝ)/t) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hu0.le)
    nlinarith only [mul_le_mul_of_nonneg_right hu (show 0 ≤ (M:ℝ)/t by positivity)]
  have hs := pow_le_pow_left₀ (by positivity) step t
  rw [mul_pow,← Real.exp_nat_mul, mul_div_cancel₀ _ (by positivity : (t:ℝ) ≠ 0)] at hs
  have he : exp (correction M t) = exp (M:ℝ) * ((t:ℝ)/M)^M := by
    unfold correction
    rw [mul_add,mul_one,exp_add,exp_nat_mul,exp_log (by positivity)]
  rw [he, div_eq_mul_inv, ← inv_pow, inv_div, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hs (by positivity)

theorem upper_A (C : Cert b 0) (hu : 1/2 ≤ C.u)
    (hM : 0 < b+⌊x⌋₊) (ht : b+⌊x⌋₊ < t) :
    mass (band b false t x) t ≤ C.A * C.u^t * exp (correction (b+⌊x⌋₊) t) := by
  let m := b+⌊x⌋₊
  have t0 : 0 < t := hM.trans ht
  have m0 : 0 < m := hM
  have pos : 0 < (m:ℝ)/t := by positivity
  have bd : (m:ℝ)/t ≤ 1 := (div_le_one (by positivity : 0 < (t:ℝ))).mpr
    (by exact_mod_cast ht.le)
  have h := (le_div_iff₀ (pow_pos pos m)).mpr (weighted C pos bd t x)
  rw [mul_div_assoc] at h
  rw [mul_assoc]
  exact h.trans (mul_le_mul_of_nonneg_left (tilt_entropy hu hM ht) C.Apos.le)

end RenewableSelfRevision.Certificates

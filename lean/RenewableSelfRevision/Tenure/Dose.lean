import RenewableSelfRevision.Tenure.Comparison
import RenewableSelfRevision.Size.Pricing
import RenewableSelfRevision.Formation.Gap

noncomputable section
namespace RenewableSelfRevision.Tenure
open Filter Real Size Topology Entry Formation.Grip

variable {x y z α β γ L U : ℝ} {a : ℕ → ℝ} {i j k : ℕ}

def input (x α : ℝ) (n : ℕ) := x*exp (-(n*α))
def material (x y z α β γ : ℝ) (i j k : ℕ) (n : ℕ) :=
  input x α n ^ i * input y β n ^ j * input z γ n ^ k

theorem absorbed (n : ℕ) :
    material x y z α β γ i j k n * exp (n*(i*α+j*β+k*γ)) = x^i * y^j * z^k := by
  simp only [material,input,mul_pow,←exp_nat_mul]
  calc
    _ = x^i * y^j * z^k * (exp (i * -(n*α))*exp (j * -(n*β))*exp (k * -(n*γ))*
      exp (n*(i*α+j*β+k*γ))) := by ring
    _ = _ := by
      rw [←exp_add,←exp_add,←exp_add,
        show (i:ℝ) * -(n*α) + j * -(n*β) + k * -(n*γ) + n*(i*α+j*β+k*γ) = 0 by ring,
        exp_zero,mul_one]

theorem material_cost (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hl : 0 < L) (hu : 0 < U)
    (ha : ∀ᶠ n in atTop, L*material x y z α β γ i j k n ≤ a n ∧
      a n ≤ U*material x y z α β γ i j k n) : paid a (i*α+j*β+k*γ) := by
  have hm : 0 < x^i*y^j*z^k := by positivity
  have h : ∀ᶠ n : ℕ in atTop, (L*(x^i*y^j*z^k))*1 ≤ a n * exp (n*(i*α+j*β+k*γ)) ∧
      a n * exp (n*(i*α+j*β+k*γ)) ≤ (U*(x^i*y^j*z^k))*1 := by
    filter_upwards [ha] with n hn
    rw [mul_one,mul_one,←absorbed (α:=α) (β:=β) (γ:=γ) n,←mul_assoc,←mul_assoc U]
    exact ⟨mul_le_mul_of_nonneg_right hn.1 (exp_pos _).le,
      mul_le_mul_of_nonneg_right hn.2 (exp_pos _).le⟩
  refine ⟨h.mono fun _ hi => lt_of_lt_of_le (by positivity) hi.1,?_⟩
  simpa only [log_one,sub_zero] using log_offset
    (Eventually.of_forall fun _ => one_pos) tendsto_natCast_atTop_atTop
    (mul_pos hl hm) (mul_pos hu hm) h

theorem price_time (ha : paid a α) :
    (∀ᶠ n in atTop, 0 < a n) ∧ Tendsto (fun n => -log (a n)/(n:ℝ)) atTop (𝓝 α) := by
  have hp := ha.positive.mono fun _ h => pos_of_mul_pos_left h (exp_pos _).le
  have he := ha.negligible.const_sub α
  rw [sub_zero] at he
  refine ⟨hp,he.congr' ?_⟩
  filter_upwards [hp,eventually_gt_atTop (0:ℕ)] with n hn hn'
  rw [log_mul hn.ne' (exp_pos _).ne',log_exp]
  field_simp
  ring

theorem scaled {a : ℝ → ℕ → ℝ} (hn : ∀ B n, 0 ≤ a B n)
    (ha : ∀ᶠ B in atTop, paid (a B) (i*(α/B^2)+j*(β/B^2)+k*(γ/B^2))) :
    Price a (fun B => (i*α+j*β+k*γ)/B^2) (i*α+j*β+k*γ) := by
  refine ⟨hn,ha.mono fun _ h => (price_time h).1,?_,?_⟩
  · filter_upwards [ha] with B hB
    rw [show (i*α+j*β+k*γ)/B^2 = i*(α/B^2)+j*(β/B^2)+k*(γ/B^2) by ring]
    exact (price_time hB).2
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with B hB using
      (mul_div_cancel₀ _ (show B^2 ≠ 0 by positivity)).symm

theorem one_dose (d j : ℕ) (τ : ℝ) :
    (2:ℝ)*τ+d*τ+j*0 = (d+2)*τ := by ring

end RenewableSelfRevision.Tenure

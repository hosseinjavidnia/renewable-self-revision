import RenewableSelfRevision.Ensemble.Information
import RenewableSelfRevision.Formation.Transfer

open Set Real MeasureTheory RenewableSelfRevision.Formation
noncomputable section
namespace RenewableSelfRevision.Ensemble.Pilot

/-- On the damaged branch attempting to open vents the outlet.
If the receipt is not used to select an opening, a0 = a1. -/
def service (θ D b a₀ a₁ : ℝ) :=
  (1-θ)*(a₀*D+(1-a₀)*b)+θ*(1-a₁)*b

def cap (θ D b d : ℝ) := max ((1-θ)*D) b + θ*D*d

theorem displaced {θ D b d a₀ a₁ : ℝ} (hθ : 0 ≤ θ)
    (hb : 0 ≤ b) (hD : b ≤ D) (hd : 0 ≤ d)
    (ha : a₀ ∈ Icc (0:ℝ) 1) (he : a₀-a₁ ≤ d) :
    service θ D b a₀ a₁ ≤ max ((1-θ)*D) b + θ*b*d ∧
    max ((1-θ)*D) b + θ*b*d ≤ cap θ D b d := by
  let V := max ((1-θ)*D) b
  have hf := mul_le_mul_of_nonneg_left (le_max_left ((1-θ)*D) b) ha.1
  have hg := mul_le_mul_of_nonneg_left (le_max_right ((1-θ)*D) b) (sub_nonneg.mpr ha.2)
  constructor
  · unfold service; linarith [mul_le_mul_of_nonneg_left he (mul_nonneg hθ hb)]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hD hθ) hd)

def limit (H J D b θ d : ℝ) :=
  H*D/2+max (J*D) (H*cap θ D b d)/2+0.001

/-- Half assigned initially correct, half wrong. The competing action
is fixed before terminal noises. A displaced service can use any pilot
history with the indicated conditional difference in opening rates. -/
theorem rival {H J D b θ d m e z a₀ a₁ x y t s : ℝ}
    (hθ : 0 ≤ θ) (hb : 0 ≤ b) (hD : b ≤ D) (hd : 0 ≤ d)
    (ha : a₀ ∈ Icc (0:ℝ) 1) (he : a₀-a₁ ≤ d)
    (hm : m ≤ H*D)
    (hx : x ≤ J*D)
    (hy : y ≤ H*service θ D b a₀ a₁)
    (hh : 0 ≤ H)
    (ht : t ∈ Icc (0:ℝ) 1) (hf : e ≤ t*x+(1-t)*y)
    (hz : z ≤ 0.001) (hs : s ≤ m/2+e/2+z) :
    s ≤ limit H J D b θ d := by
  have hu := displaced hθ hb hD hd ha he
  have hv := hy.trans (mul_le_mul_of_nonneg_left (hu.1.trans hu.2) hh)
  have he₁ := mul_le_mul_of_nonneg_left (hx.trans (le_max_left _ (H*cap θ D b d))) ht.1
  have he₂ := mul_le_mul_of_nonneg_left (hv.trans (le_max_right (J*D) _)) (sub_nonneg.mpr ht.2)
  unfold limit
  linarith

/-- With conditional likelihoods p and r for the observed receipt,
opening has only its sound service mass. -/
theorem signal {θ D b p r t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    let on := (1-θ)*D*p
    let off := b*((1-θ)*p+θ*r)
    t*on+(1-t)*off ≤ max on off ∧
    ∃ t ∈ Icc (0:ℝ) 1, t*on+(1-t)*off = max on off := by
  intro on off
  constructor
  · linarith [mul_le_mul_of_nonneg_left (le_max_left on off) ht.1,
      mul_le_mul_of_nonneg_left (le_max_right on off) (sub_nonneg.mpr ht.2)]
  rcases le_total on off with h|h
  · exact ⟨0,left_mem_Icc.mpr zero_le_one,by simp [max_eq_right h]⟩
  exact ⟨1,right_mem_Icc.mpr zero_le_one,by simp [max_eq_left h]⟩

theorem upper :
    limit 0.819 0.001 Plant.catalyst.upper 0.420 0.4 0.03 < 0.542294 ∧
    limit 0.95 0.05 Plant.exchange.upper 0.501 0.4 0.03 < 0.729181 := by
  norm_num [Plant.upper,limit,cap,max_def]

end RenewableSelfRevision.Ensemble.Pilot

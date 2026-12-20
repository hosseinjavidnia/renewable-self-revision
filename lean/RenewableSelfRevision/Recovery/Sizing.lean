import RenewableSelfRevision.Recovery.Calibration
import RenewableSelfRevision.Exchange.Clock
import RenewableSelfRevision.Exchange.Budget
import RenewableSelfRevision.Hardware.Capital
noncomputable section
namespace RenewableSelfRevision.Recovery
open Filter Set Topology Real RenewableSelfRevision.Learning RenewableSelfRevision.Formation
open scoped RealInnerProductSpace Classical

variable {i : Plant} {C p ε : ℝ}

namespace Sizing

def bits (n : ℕ) := ⌈log (n+1:ℝ)/log 2⌉₊

theorem words (n : ℕ) : n < 2 ^ bits n := by
  have hh : log ((n:ℝ)+1) ≤ bits n * log 2 :=
    (div_le_iff₀ (log_pos (by norm_num))).mp (Nat.le_ceil _)
  rw [← log_pow,log_le_log_iff (by positivity) (by positivity)] at hh
  exact_mod_cast (show (n:ℝ)+1 ≤ 2^bits n from hh)

theorem signed {m : ℕ} (x : ℤ) (hx : |x| ≤ (m:ℤ)) :
    (x+m).toNat < 2 ^ bits (2*m+1) ∧ ((x+m).toNat:ℤ)-m = x := by
  obtain ⟨hl,hu⟩ := abs_le.mp hx
  exact ⟨lt_of_le_of_lt (by omega) (words (2*m+1)),by omega⟩

theorem product {a b k n : ℕ} (ha : a < 2^k) (hb : b < 2^n) :
    a*b < 2^(k+n) ∧ a+b < 2^(max k n+1) := by
  rw [pow_add,pow_succ]
  refine ⟨Nat.mul_lt_mul_of_lt_of_lt ha hb,?_⟩
  have h₁ := Nat.pow_le_pow_right (by decide : 0 < 2) (le_max_left k n)
  have h₂ := Nat.pow_le_pow_right (by decide : 0 < 2) (le_max_right k n)
  omega

theorem width {W : ℕ} (hw : 2 ≤ W) :
    (1+bits (W+1):ℝ) ≤ 6*(1+log W) := by
  have hh : (2:ℝ) ≤ W := by exact_mod_cast hw
  have hz : (0:ℝ) < W := by linarith
  have hl : 1/2 ≤ log 2 := by
    rw [le_log_iff_exp_le (by norm_num)]
    have he := exp_one_lt_d9
    nlinarith [show exp (1/2)*exp (1/2)=exp 1 by rw [←exp_add];norm_num]
  have hp : (0:ℝ) < log 2 := by linarith
  have hu : log (W+1+1:ℝ) ≤ log 2 + log W := by
    rw [←log_mul (by norm_num) hz.ne']
    exact log_le_log (by positivity) (by linarith)
  have hg : (bits (W+1):ℝ) < log (W+1+1:ℝ)/log 2 + 1 := by
    unfold bits
    rw [Nat.cast_add,Nat.cast_one]
    exact Nat.ceil_lt_add_one (div_nonneg (log_nonneg (by linarith)) hp.le)
  have hx : 0 ≤ log W := log_nonneg (by linarith)
  have hi := (div_le_iff₀ hp).mpr
    (show log (W+1+1:ℝ) ≤ (1+2*log W)*log 2 by nlinarith)
  linarith

def tank (K : ℕ) : Latches.Tank :=
  ⟨1000*K+998,K+1,K+1,by omega⟩

theorem spanning (K : ℕ) {d : ℝ} (hd : d ∈ Icc (0:ℝ) 0.001)
    (hp : p ∈ Icc (0.995:ℝ) 1) :
    Forecast.Allowed (tank K) d p ∧ Exchange.capacity K ≤ (tank K).W ∧
    10*((tank K).a+(tank K).b+K) ≤ (tank K).W+2 ∧
    (tank K).a+(tank K).b+2*K ≤ (tank K).W := by
  rw [(Exchange.limits K).2.2.1]
  refine ⟨⟨?_,rfl,hd,hp⟩,?_,?_,?_⟩
  · simp [tank]; ring
  all_goals simp only [tank]; omega

theorem choose (base c j : ℕ) : ∃ K : ℕ,
    base+c*(1+bits ((tank K).W+1))^j < K ∧
    25*K < (tank K).W := by
  let A : ℝ := base+c*6^j+1
  have ha : 0 < A := by unfold A;positivity
  obtain ⟨D,_,hh⟩ := Hardware.Lane.funded A ha j
  let K := ⌈D*Hardware.Lane.volume 1⌉₊
  let W := (tank K).W
  have hw : 2 ≤ W := by unfold W tank;simp
  have h : A + A*(1+log W)^j < K := by
    simpa [Hardware.Lane.volume,K,W,tank,Hardware.Lane.cap] using (hh 1 le_rfl).2.2.2.1
  have hu : 0 ≤ log W := log_nonneg (by exact_mod_cast (show 1 ≤ W by omega))
  have hg := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (width hw) j) (Nat.cast_nonneg (α:=ℝ) c)
  rw [mul_pow] at hg
  have ht := mul_le_mul_of_nonneg_right (show (c:ℝ)*6^j ≤ A by unfold A;linarith)
    (show 0 ≤ (1+log W)^j by positivity)
  have he : (base:ℝ)+c*(1+(bits (W+1):ℝ))^j < K := by
    linarith [show (base:ℝ) ≤ A by unfold A;linarith [show 0 ≤ (c:ℝ)*6^j by positivity]]
  refine ⟨K,by exact_mod_cast he,?_⟩
  unfold tank;simp;omega

end Sizing
end RenewableSelfRevision.Recovery

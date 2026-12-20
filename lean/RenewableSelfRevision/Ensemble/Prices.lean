import RenewableSelfRevision.Ensemble.Ages
import RenewableSelfRevision.Hardware.Growth

open Real Set Filter Topology
open RenewableSelfRevision.Supply RenewableSelfRevision.Size
open RenewableSelfRevision.Learning (repair repair_eq)
noncomputable section
namespace RenewableSelfRevision.Ensemble

def paidLayers (C r : ℝ) (V : ℕ → ℕ) (B : ℕ) := if B = 0 then 0 else C*r^(V B)

theorem volume_price {C r γ j : ℝ} (hc : 0 < C) (hr : r ∈ Ioo (0:ℝ) 1)
    (hg : 0 < γ) (hj : 0 < j) {V : ℕ → ℕ}
    (hv : Tendsto (fun B => (V B:ℝ)/(B:ℝ)^γ) atTop (𝓝 j)) :
    Formation (paidLayers C r V) (-log r*j) γ := by
  have hp := hr.1
  refine ⟨hg,mul_pos (neg_pos.mpr (log_neg hp hr.2)) hj,?_,by simp [paidLayers],?_,?_⟩
  · intro B
    unfold paidLayers
    split <;> positivity
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with B hB
    simp only [paidLayers,if_neg hB.ne']
    positivity
  have ht := (tendsto_rpow_atTop hg).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have he := (hv.const_mul (-log r)).sub (ht.const_div_atTop (log C))
  rw [sub_zero] at he
  refine he.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with B hB
  simp only [paidLayers,if_neg hB.ne',Real.log_mul hc.ne' (pow_pos hp _).ne',Real.log_pow,
    Function.comp_apply]
  ring

theorem serial_price {C r : ℝ} (hc : 0 < C) (hr : r ∈ Ioo (0:ℝ) 1) :
    Formation (paidLayers C r id) (-log r) 1 := by
  rw [←mul_one (-log r)]
  refine volume_price hc hr one_pos one_pos (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_gt_atTop (0:ℕ)] with B hB
  simp [hB.ne']

theorem cap_price {a c f k t w : ℝ} (ha : 0 < a) (hc : 0 < c) (hf : 0 ≤ f)
    (hk : 0 < k) (ht : 0 < t) (hw : 0 < w) :
    let r := repair a (c+f) t * repair k 0 w
    let C := repair c (a+f) t
    r = a/(a+c+f) * (1-exp (-((a+c+f)*t))) * (1-exp (-(k*w))) ∧
    C = c/(a+c+f) * (1-exp (-((a+c+f)*t))) ∧ Formation (paidLayers C r id) (-log r) 1 := by
  have h : 0 < a+c+f := by positivity
  dsimp
  rw [repair_eq a (c+f) t (by positivity),repair_eq k 0 w (by positivity),
    repair_eq c (a+f) t (by positivity),show c+(a+f) = a+c+f by ring,
    ←add_assoc,add_zero,div_self hk.ne',one_mul]
  have hs : 0 < 1-exp (-((a+c+f)*t)) :=
    sub_pos.mpr (exp_lt_one_iff.mpr (by simpa using mul_pos h ht))
  have hs' : 0 < 1-exp (-(k*w)) :=
    sub_pos.mpr (exp_lt_one_iff.mpr (by simpa using mul_pos hk hw))
  refine ⟨rfl,rfl,serial_price (by positivity) ⟨by positivity,?_⟩⟩
  refine lt_trans (mul_lt_of_lt_one_right (by positivity) (sub_lt_self _ (exp_pos _))) ?_
  refine lt_trans (mul_lt_of_lt_one_right (by positivity) (sub_lt_self _ (exp_pos _))) ?_
  exact (div_lt_one h).mpr (by linarith)

def loss (Z : ℕ → ℝ) (R : ℝ) (n : ℕ) := -log (Z n / R^n)

theorem competition {Z Y : ℕ → ℝ} {R U : ℝ} {n : ℕ}
    (hz : 0 < Z n) (hy : 0 < Y n) (hr : 0 < R) (hu : 0 < U) :
    log (Z n / Y n) = n*log (R/U)-loss Z R n + loss Y U n := by
  rw [loss,loss,Real.log_div hz.ne' hy.ne',Real.log_div hr.ne' hu.ne',
    Real.log_div hz.ne' (pow_pos hr _).ne',Real.log_div hy.ne' (pow_pos hu _).ne',
    log_pow,log_pow]
  ring

namespace Machine
variable {S : Type*} [Fintype S] 
    {b u q l D : ℝ} (T : Machine S b u q l D) {p : ℕ → ℝ}
    {P : ℕ → ℕ → ℝ} {α γ κ χ a : ℝ} {w : ℕ → ℝ}

theorem mix_normal (n : ℕ) : mix p (T.normal P) n =
    mix p P n / ((1+(n:ℝ))^T.degree * ideal b u T.root^n) := by
  simp only [mix,normal,←mul_div_assoc,tsum_div_const]

theorem selected_normal (s : Set ℕ) (n : ℕ) : selected p (T.normal P) n s =
    selected p P n s / ((1+(n:ℝ))^T.degree * ideal b u T.root^n) := by
  rw [selected,selected,←tsum_div_const]
  exact tsum_congr fun j => by
    by_cases hj : j ∈ s <;> simp [hj,normal,mul_div_assoc]

theorem share (h : Size.Result p (T.normal P) w γ a) :
    (∀ᶠ n in atTop, 0 < mix p P n) ∧
    ∀ ε > (0:ℝ), Tendsto (fun n => outsideMass p P w ε n / mix p P n) atTop (𝓝 0) := by
  have hr := T.inlet.pos
  refine ⟨?_,fun ε he => (h.concentration ε he).congr' (Eventually.of_forall fun n => ?_)⟩
  · filter_upwards [h.positive] with n hn
    rw [mix_normal] at hn
    exact (lt_div_iff₀ (by positivity)).mp hn |>.trans_eq' (zero_mul _).symm
  rw [outsideMass,T.selected_normal,T.mix_normal,div_div_div_cancel_right₀ (by positivity)]
  rfl

theorem correction (h : Size.Result p (T.normal P) w γ a) :
    Tendsto (fun n => (loss (mix p P) (ideal b u T.root) n + T.degree*log (1+(n:ℝ))) /
      (a*w n^γ)) atTop (𝓝 1) := by
  have hr := T.inlet.pos
  refine h.log_cost.congr' ?_
  filter_upwards [(T.share h).1] with n hn
  rw [T.mix_normal,loss,Real.log_div hn.ne' (by positivity),Real.log_mul (by positivity)
    (by positivity),log_pow,Real.log_div hn.ne' (by positivity)]
  ring

end Machine
end RenewableSelfRevision.Ensemble

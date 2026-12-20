import RenewableSelfRevision.JointLearning.Dynamics
import RenewableSelfRevision.Learning.Precision

noncomputable section
namespace RenewableSelfRevision.JointLearning
open Filter Topology Set Real Finset
open scoped Classical
open RenewableSelfRevision.Learning RenewableSelfRevision.Latches

def conservative (W : ℕ) : ℝ := 1/((W:ℝ)^5*(Nat.sqrt W:ℝ))

theorem log_cost {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ W : ℝ in atTop, 2 * log (2*W^12*(W^12+1)/δ) ≤ W := by
  have he := isLittleO_log_id_atTop.tendsto_div_nhds_zero.eventually
    (gt_mem_nhds (show (0:ℝ) < 1/96 by norm_num))
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (4*log (4/δ)),he]
    with W hW hu hl
  have hw : 0 < W := by linarith
  have hL := (div_lt_iff₀ hw).mp (show log W/W < 1/96 from hl)
  have he' : 2*W^12*(W^12+1)/δ ≤ 4/δ*W^24 := by
    have hg : 1 ≤ W^12 := one_le_pow₀ hW
    field_simp
    linarith
  have hi := log_le_log (by positivity) he'
  rw [log_mul (by positivity) (by positivity),log_pow] at hi
  norm_num at hi
  linarith

theorem rational_ceil {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ W : ℕ in atTop,
      radius δ ((W^12:ℕ):ℝ) ≤ conservative W ∧
      conservative W ≤ 2/((W:ℝ)^5*sqrt W) := by
  filter_upwards [eventually_ge_atTop 1,tendsto_natCast_atTop_atTop.eventually (log_cost hd)]
    with W hw h
  have hp : (0:ℝ) < W := by exact_mod_cast hw
  have hn : (1:ℝ) ≤ Nat.sqrt W := by exact_mod_cast (Nat.le_sqrt.mpr (by simpa using hw)
    : 1 ≤ Nat.sqrt W)
  have hx : (0:ℝ) < Nat.sqrt W := by linarith
  have hs : (Nat.sqrt W:ℝ)^2 ≤ W := by
    rw [sq];exact_mod_cast Nat.sqrt_le W
  have ht : sqrt W ≤ 2*(Nat.sqrt W:ℝ) := by
    have hb : (W:ℝ) < ((Nat.sqrt W:ℝ)+1)^2 := by rw [sq];exact_mod_cast Nat.lt_succ_sqrt W
    exact (sqrt_le_iff.mpr ⟨by positivity,hb.le⟩).trans (by linarith)
  unfold conservative radius
  rw [Nat.cast_pow]
  constructor
  · refine sqrt_le_iff.mpr ⟨by positivity,(div_le_div_of_nonneg_right h (by positivity)).trans ?_⟩
    field_simp
    exact hs
  · field_simp
    linarith



theorem slowly : Tendsto (fun W : ℕ => (Nat.sqrt W:ℝ)) atTop atTop := by
  apply tendsto_natCast_atTop_atTop.comp
  refine tendsto_atTop.mpr ?_
  intro n
  exact eventually_atTop.2 ⟨n*n,fun W h => Nat.le_sqrt.mpr h⟩

def priceRadius (W : ℕ) (M : ℝ) :=
  conservative W/Scaling.forecast W + M*(Scaling.forecast W)^2/6 + conservative W

theorem precision {δ G : ℝ} (hd : 0 < δ) (hg : 0 < G) (M : ℝ) :
    ∀ᶠ W : ℕ in atTop, let t := Scaling.forecast W
      radius δ ((W^12:ℕ):ℝ) ≤ conservative W ∧
      4*conservative W ≤ t^2 ∧
      2*priceRadius W M < G/(W:ℝ)^3 := by
  have he : Tendsto (fun W : ℕ => 4/(Nat.sqrt W:ℝ)+M/(W:ℝ)/3) atTop (𝓝 0) := by
    have hg : Tendsto (fun W : ℕ => M/(W:ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa using ((tendsto_const_nhds (x:=(4:ℝ))).div_atTop slowly).add (hg.div_const 3)
  filter_upwards [rational_ceil hd,slowly.eventually (eventually_ge_atTop (4:ℝ)),
    eventually_ge_atTop 1,he.eventually (gt_mem_nhds hg)] with W hw hp hW hi
  have h1 : (1:ℝ) ≤ W := by exact_mod_cast hW
  have h2 : (0:ℝ) < W := by linarith
  have h3 : (0:ℝ) < Nat.sqrt W := by linarith
  refine ⟨hw.1,?_,?_⟩
  · unfold conservative Scaling.forecast
    field_simp
    nlinarith
  · refine lt_of_le_of_lt ?_ (div_lt_div_of_pos_right hi (by positivity : 0 < (W:ℝ)^3))
    unfold priceRadius conservative Scaling.forecast
    field_simp
    nlinarith

theorem fit (n : ℕ) (C : ℝ) :
    ∀ᶠ W : ℕ in atTop, C * (log W)^n < (W:ℝ) := by
  have ht := ((isLittleO_pow_exp_atTop (n:=n)).tendsto_div_nhds_zero.comp
    (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ)))).const_mul C
  rw [mul_zero] at ht
  filter_upwards [eventually_gt_atTop 0,ht.eventually (gt_mem_nhds zero_lt_one)]
    with W hw hh
  have hp : (0:ℝ) < W := by exact_mod_cast hw
  change C * ((log W)^n/exp (log W)) < 1 at hh
  rw [exp_log hp,←mul_div_assoc,div_lt_iff₀ hp,one_mul] at hh
  exact hh

theorem register (d : ℕ) {W : ℕ} (hw : 2 ≤ W) {x : ℕ} (hx : x ≤ W^d) :
    x < 2^(Nat.log 2 (W^d) + 1) ∧
      (Nat.log 2 (W^d):ℝ) + 1 ≤ ((d:ℝ)+1)/log 2 * log W := by
  have hp : (0:ℕ) < W := by omega
  have hW : (2:ℝ) ≤ W := by exact_mod_cast hw
  have hr : 0 < log 2 := log_pos (by norm_num)
  constructor
  · exact hx.trans_lt ((Nat.log_eq_iff (b:=2) (n:=W^d) (Or.inr
      ⟨by decide,by positivity⟩)).mp rfl).2
  have ht : (2:ℝ)^(Nat.log 2 (W^d)) ≤ (W:ℝ)^d := by
    exact_mod_cast Nat.pow_log_le_self 2 (by positivity : W^d ≠ 0)
  have he := log_le_log (by positivity) ht
  rw [log_pow,log_pow] at he
  rw [div_mul_eq_mul_div,le_div_iff₀ hr]
  linarith [log_le_log (by norm_num) hW]


end RenewableSelfRevision.JointLearning

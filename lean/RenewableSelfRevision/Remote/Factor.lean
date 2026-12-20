import RenewableSelfRevision.Remote.Mode
import RenewableSelfRevision.Remote.Extremes

/-! Common independent service, with the finite entry cost left in. -/
noncomputable section
namespace RenewableSelfRevision.Remote
open Finset Filter Real
open scoped Classical Topology

def funded (a r : ℝ) (P : ℕ → ℝ) (n : ℕ) := a * r^n * P n
def nth (P : ℕ → ℝ) (n : ℕ) := (P n) ^ ((n:ℝ)⁻¹)
def factor (P : ℕ → ℝ) := limsup (nth P) atTop
def renewal (a r p : ℝ) (s : Bool) (B : ℕ) := factor (funded a r (probability p B s))

variable {a r p k : ℝ} {B : ℕ}

theorem funded_limit {P : ℕ → ℝ} {v : ℝ} (ha : 0 < a) (hr : 0 < r)
    (hv : 0 < v) (hp : ∀ n, 0 < P n) (hl : Tendsto (fun n : ℕ => log (P n)/n) atTop (𝓝 (log v))) :
    Tendsto (nth (funded a r P)) atTop (𝓝 (r*v)) := by
  have hh := ((Sparse.log_power_limit ha hr).add hl).rexp
  rw [exp_add,exp_log hr,exp_log hv] at hh
  refine hh.congr fun n => ?_
  simp only [nth,funded,rpow_def_of_pos (mul_pos (mul_pos ha (pow_pos hr n)) (hp n)),
    log_mul (mul_pos ha (pow_pos hr n)).ne' (hp n).ne',add_mul,div_eq_mul_inv]

theorem Mode.bounds (h : Mode B p k) (s : Bool) :
    ∃ b D : ℝ, 0 < b ∧ 0 < D ∧ (∀ n, b * root B p k ^ n ≤ probability p B s n) ∧
      (∀ n, probability p B s n ≤ D * root B p k ^ n) := by
  obtain ⟨C,hC,hc⟩ := h.compare
  have hB := h.capacity
  let z : ℤ := if s then 0 else B
  have hz : valid B z := by unfold z valid; split <;> omega
  have he : dist B z s = B := by cases s <;> simp [dist,z]
  have hw : 0 < wave B k z s := by
    rw [wave,if_pos hz,he]
    exact h.sine_pos (by omega) le_rfl
  let K := ((Icc (0:ℤ) B).card:ℝ) * C / root B p k
  refine ⟨_,max 1 K,hw,lt_of_lt_of_le one_pos (le_max_left _ _),?_,?_⟩
  · intro n
    rw [mul_comm]
    exact (h.lower z s n).trans (band_lower h.exchange h.stay z)
  rintro (_|n)
  · simp [probability,test,avg,path,good,paid,gate]
  have hpos := h.pos
  refine (band_upper h.exchange h.stay).trans ?_
  refine (sum_le_sum (g:=fun _ => C * root B p k ^ n) fun i _ => ?_).trans ?_
  · refine (h.iterate (f:=fun i s m => band p B i s (m+1)) C
      (fun i s m => band_next p B i s (m+1)) hc i s n).trans ?_
    exact mul_le_of_le_one_right (by positivity) (wave_le _ _ _ _)
  rw [sum_const,nsmul_eq_mul]
  refine le_trans (b:=K * root B p k ^ (n+1)) ?_
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  unfold K
  rw [pow_succ]
  exact le_of_eq (by field_simp)

theorem Mode.limit (h : Mode B p k) (ha : 0 < a) (hr : 0 < r) (s : Bool) :
    Tendsto (nth (funded a r (probability p B s))) atTop (𝓝 (r * root B p k)) := by
  obtain ⟨_,_,hb,hD,lo,hi⟩ := h.bounds s
  exact funded_limit ha hr h.pos (fun n => (mul_pos hb (pow_pos h.pos _)).trans_le (lo n))
    (Sparse.log_squeeze (m:=0) h.pos hb hD one_pos lo (fun n => by simpa using hi n))

theorem Mode.factor_eq (h : Mode B p k) (ha : 0 < a) (hr : 0 < r) (s : Bool) :
    renewal a r p s B = r * root B p k := (h.limit ha hr s).limsup_eq

theorem extinct (a r : ℝ) (s : Bool) (B : ℕ) :
    Tendsto (nth (funded a r (probability 0 B s))) atTop (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop B] with n hn
  have h : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  simp [nth,funded,no_swap,not_le.mpr hn,zero_rpow (inv_pos.mpr h).ne']

theorem unconditional (ha : 0 < a) (hr : 0 < r) (s : Bool) (hB : 0 < B) :
    Tendsto (nth (funded a r (probability 1 B s))) atTop (𝓝 r) := by
  simpa only [mul_one] using funded_limit (P:=probability 1 B s) ha hr one_pos
    (by simp [alternating B _ _ hB]) (by simp [alternating B _ _ hB])

def fairAngle (B : ℕ) := π / ((B:ℝ)+2)

theorem fair_identity (B : ℕ) : ((B:ℝ)+1)*fairAngle B = π - fairAngle B := by
  unfold fairAngle
  field_simp
  ring

theorem fair_root (B : ℕ) : root B (1/2) (fairAngle B) = cos (fairAngle B) := by
  rw [root,fair_identity,cos_pi_sub]
  ring

theorem fair_mode (hB : 0 < B) : Mode B (1/2) (fairAngle B) := by
  have h : 0 < fairAngle B := by unfold fairAngle; positivity
  have hl : (0:ℝ) < B := by exact_mod_cast hB
  refine ⟨hB,by norm_num,by norm_num,h,?_,?_,?_⟩
  · rw [fair_identity]; linarith
  · rw [fair_identity,sin_pi_sub]; ring
  rw [fair_root]
  exact cos_pos_of_mem_Ioo ⟨by linarith [pi_pos],
    div_lt_div_of_pos_left pi_pos (by norm_num) (by linarith)⟩

theorem fair_exact (ha : 0 < a) (hr : 0 < r) (s : Bool) (hB : 0 < B) :
    renewal a r (1/2) s B = r * cos (π/((B:ℝ)+2)) := by
  rw [(fair_mode hB).factor_eq ha hr s,fair_root]
  rfl

end RenewableSelfRevision.Remote

import RenewableSelfRevision.Remote.Cost
import RenewableSelfRevision.Sparse.Minimize

noncomputable section
namespace RenewableSelfRevision.Remote
open Filter Real Matrix Sparse Sparse.Residual
open scoped Classical Topology

def hold (B : ℕ) (d : ℝ) : Matrix (Site B) (Site B) ℝ :=
  (1-2*d) • (1:Matrix (Site B) (Site B) ℝ) + (2*d) • matrix B 0
def rate (B : ℕ) (d : ℝ) := 1-2*d+2*d*cos (start B)
def profile (B : ℕ) (j : ℝ) := cos (start B*(j+1/2))
def scalar (a r d : ℝ) (B : ℕ) :=
  factor (funded a r (survival (hold B d) (Pi.single 0 1)))

variable {B : ℕ} {a r d : ℝ}

theorem hold_row (B : ℕ) (d : ℝ) (x : Site B → ℝ) (i : Site B) :
    (hold B d *ᵥ x) i = (1-2*d)*x i +
      d*(if hi : i.val < B then x ⟨i.val+1,by omega⟩ else 0) +
      d*(if hi : 0 < i.val then x ⟨i.val-1,by omega⟩ else x 0) := by
  simp only [hold,add_mulVec,smul_mulVec,one_mulVec,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    Residual.row,neg_zero,zero_div,exp_zero,one_mul]
  ring

theorem hold_nn (hd : 0 ≤ d) (hd' : d ≤ 1/2) (B : ℕ) : NN (hold B d) := by
  intro i j
  simp only [hold,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,one_apply]
  exact add_nonneg (mul_nonneg (by linarith) (by split <;> simp))
    (mul_nonneg (by positivity) (nn _ _ _ _))

theorem ends (B : ℕ) :
    profile B (-1) = profile B 0 ∧ profile B (B+1) = 0 := by
  unfold profile
  constructor
  · rw [show start B*(-1+1/2) = -(start B*(0+1/2)) by ring,cos_neg]
  rw [show start B*((B:ℝ)+1+1/2) = π/2 by unfold start; field_simp; ring,cos_pi_div_two]

theorem cosine_profile (B : ℕ) (j : Site B) :
    mode B (start B) j = profile B j.val := by
  rw [profile,mode,←sin_pi_div_two_sub]
  congr 1
  unfold start
  field_simp
  ring

theorem hold_mode (B : ℕ) (d : ℝ) :
    hold B d *ᵥ mode B (start B) = rate B d • mode B (start B) := by
  rw [hold,add_mulVec,smul_mulVec,smul_mulVec,one_mulVec,
    mode_row _ (by simp [start_ratio]) (start_mem B),smul_smul,←add_smul]
  rfl

theorem rate_pos (hd : 0 ≤ d) (hd' : d ≤ 1/2) (B : ℕ) : 0 < rate B d := by
  rcases hd.eq_or_lt with rfl|h
  · simp [rate]
  exact add_pos_of_nonneg_of_pos (by linarith)
    (mul_pos (by positivity) (cosine_pos (start_mem B)))

theorem hold_radius (hd : 0 ≤ d) (hd' : d ≤ 1/2) (B : ℕ) : radius (hold B d) = rate B d :=
  positive_radius (hold_nn hd hd' B) (rate_pos hd hd' B).le (mode_pos (start_mem B))
    (hold_mode B d)

theorem hold_limit (ha : 0 < a) (hr : 0 < r) (hd : 0 ≤ d) (hd' : d ≤ 1/2) (B : ℕ)
    {u : Site B → ℝ} (hu : 0 ≤ u) (hs : ∃ i, 0 < u i) :
    Tendsto (nth (funded a r (survival (hold B d) u))) atTop (𝓝 (r*rate B d)) := by
  have hh := eigen_growth (hold_nn hd hd' B) (rate_pos hd hd' B) (mode_pos (start_mem B))
    (hold_mode B d) hu hs
  exact funded_limit ha hr (rate_pos hd hd' B) hh.1 hh.2

theorem hold_exact (ha : 0 < a) (hr : 0 < r) (hd : 0 ≤ d) (hd' : d ≤ 1/2) (B : ℕ) :
    scalar a r d B = r * rate B d := by
  apply (hold_limit ha hr hd hd' B (u:=Pi.single 0 1) _ _).limsup_eq
  · intro j
    simp [Pi.single_apply]
    split <;> simp
  exact ⟨0,by simp⟩

theorem scalar_exact (ha : 0 < a) (hr : 0 < r) (B : ℕ) :
    scalar a r (1/2) B = r * cos (π/(2*B+3)) := by
  rw [hold_exact ha hr (by norm_num) le_rfl,rate,start]
  ring

theorem start_zero : Tendsto start atTop (𝓝 0) := by
  exact (tendsto_atTop_add_const_right _ 3 (Tendsto.const_mul_atTop
    (by norm_num : (0:ℝ) < 2) tendsto_natCast_atTop_atTop)).const_div_atTop π

theorem start_scale : Tendsto (fun B : ℕ => (B:ℝ) * start B) atTop (𝓝 (π/2)) := by
  have ht := ((start_zero.const_mul 3).const_sub π).div_const 2
  rw [mul_zero,sub_zero] at ht
  exact ht.congr (by intro n; unfold start; field_simp; ring)

theorem hold_cost (ha : 0 < a) (hr : 0 < r) (hd : 0 ≤ d) (hd' : d ≤ 1/2) :
    Tendsto (fun B : ℕ => (B:ℝ)^2*log (r/scalar a r d B)) atTop (𝓝 (π^2*(2*d)/8)) := by
  have hl := (((continuous_cos.tendsto 0).comp start_zero).const_mul (2*d)).const_add (1-2*d)
  rw [cos_zero,mul_one,sub_add_cancel] at hl
  have hh := (cosine_cost start_zero start_scale).const_mul (2*d)
  rw [show 2*d*((π/2)^2/2) = π^2*(2*d)/8 by ring] at hh
  have ht : Tendsto (fun B : ℕ => (B:ℝ)^2 * (1-rate B d)) atTop (𝓝 (π^2*(2*d)/8)) :=
    hh.congr (by intro n; unfold rate; ring)
  exact (log_cost hl hr ht).congr (by intro n; rw [hold_exact ha hr hd hd' n]; rfl)

theorem fourfold (ha : 0 < a) (hr : 0 < r) (s : Bool) :
    Tendsto (fun B : ℕ => log (r/renewal a r (1/2) s B) / log (r/scalar a r (1/2) B))
      atTop (𝓝 4) := by
  have hh := (swap_cost ha hr (p:=1/2) (by norm_num) (by norm_num) s).div
    (hold_cost ha hr (d:=1/2) (by norm_num) le_rfl) (by positivity)
  rw [show π^2/2*((1-1/2)/(1/2))/(π^2*(2*(1/2))/8) = 4 by field_simp; ring] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with B hB
  exact mul_div_mul_left _ _ (by positivity)

end RenewableSelfRevision.Remote

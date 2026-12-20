import RenewableSelfRevision.Energy.Average

noncomputable section
namespace RenewableSelfRevision.Energy
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace Classical
variable {ι : Type*} [Fintype ι] {G D : Set (ι → ℝ)}
  {f : Space ι} {M r η : ℝ}

theorem ahead_inner (v : ι → ℝ) (hf : supported (quadrant ι) f) :
    ⟪f,move v f⟫ = ⟪f,ahead v f⟫ := by
  rw [inner_eq,inner_eq]
  refine integral_congr_ae ?_
  filter_upwards [move_ae v f,ahead_ae v f,hf] with x hl hr h
  by_cases hx : 0 ≤ x
  · rw [hl,hr,if_pos hx]
  · rw [h hx,zero_mul,zero_mul]

theorem supported.mono (h : supported D f) (hle : D ⊆ G) :
    supported G f :=
  Eventually.mono h fun _ hx hn => hx (mt (@hle _) hn)

theorem l1_bound (hD : IsCompact D) (hf : supported D f) :
    (∫ x, ‖f x‖) ≤ ‖f‖^2 + volume.real D := by
  have hh : Integrable (D.indicator (fun _ => (1:ℝ))) volume :=
    (integrableOn_const hD.measure_lt_top.ne).integrable_indicator hD.measurableSet
  rw [norm_sq,← setIntegral_one_eq_measureReal,← integral_indicator hD.measurableSet,
    ← integral_add (Lp.memLp f).integrable_sq hh]
  refine integral_mono_ae (integrable_cut _ hf hD).norm
    ((Lp.memLp f).integrable_sq.add hh) ?_
  filter_upwards [hf] with x hx
  by_cases h : x ∈ D
  · rw [indicator_of_mem h,Real.norm_eq_abs]
    apply abs_le.mpr
    constructor <;> nlinarith [sq_nonneg (f x + 1),sq_nonneg (f x - 1)]
  · simp [hx h,h]

theorem average_bound (hD : IsCompact D) (hG : IsCompact G) (hf : supported D f)
    (hr : 0 ≤ r) (ha : ∀ x ∈ D, |⟪f,move (-x) (oneOn hG)⟫| ≤ r) :
    (∫ v in G, ⟪f,move v f⟫) ≤ (‖f‖^2 + volume.real D) * r := by
  rw [swap hG f f hD hf hf]
  have hi := (integrable_cut _ hf hD).norm.mul_const r
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (l1_bound hD hf) hr)
  rw [← integral_mul_const]
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le hi ?_
  filter_upwards [hf] with x hx
  by_cases h : x ∈ D
  · rw [norm_mul,Real.norm_eq_abs (⟪_,_⟫)]
    exact mul_le_mul_of_nonneg_left (ha x h) (norm_nonneg _)
  · simp [hx h]

theorem estimate (hD : IsCompact D) (hG : IsCompact G) (hf : supported D f)
    (ho : D ⊆ quadrant ι) (hM : ‖f‖ ≤ M)
    (hl : ∀ v ∈ G, ‖ahead v f - f‖ ≤ η)
    (hr : 0 ≤ r) (ha : ∀ x ∈ D, |⟪f,move (-x) (oneOn hG)⟫| ≤ r) :
    volume.real G * (‖f‖^2-M*η) ≤ (M^2 + volume.real D) * r := by
  refine le_trans ?_ ((average_bound hD hG hf hr ha).trans
    (mul_le_mul_of_nonneg_right (add_le_add_right
      (pow_le_pow_left₀ (norm_nonneg _) hM 2) _) hr))
  rw [← smul_eq_mul,← setIntegral_const]
  have hi : Continuous (fun v => ⟪f,move v f⟫) := continuous_const.inner (move_cont f)
  refine setIntegral_mono_on (integrableOn_const hG.measure_lt_top.ne)
    (hi.continuousOn.integrableOn_compact hG) hG.measurableSet ?_
  intro v hv
  have he := (abs_le.mp (abs_real_inner_le_norm f (ahead v f-f))).1
  rw [inner_sub_right,real_inner_self_eq_norm_sq] at he
  rw [ahead_inner _ (hf.mono ho)]
  linarith [mul_le_mul hM (hl v hv) (norm_nonneg _) ((norm_nonneg _).trans hM)]

end RenewableSelfRevision.Energy

import RenewableSelfRevision.Energy.Coordinate
import RenewableSelfRevision.TraceWalk.Basic

noncomputable section
namespace RenewableSelfRevision.TraceOperator
open RenewableSelfRevision.Energy RenewableSelfRevision.TraceWalk Set MeasureTheory Filter
open scoped RealInnerProductSpace Classical

variable {ι : Type*} [Fintype ι] (v m : ι → ℝ) {G : Set (ι → ℝ)}
  (hG : MeasurableSet G) (B : ℝ)

def reflectedPair (i : ι) : Space ι →L[ℝ] Space ι :=
  move (Pi.single i B⁻¹) + move (-(Pi.single i B⁻¹)) +
    Real.exp (-(m i/v i)*B⁻¹) • mask (wall_meas i B⁻¹)

def raw : Space ι →L[ℝ] Space ι :=
  (1 - (∑ i, v i) / clock v) • ContinuousLinearMap.id ℝ (Space ι) +
    ∑ i, (v i / (2 * clock v)) • reflectedPair v m B i

def step : Space ι →L[ℝ] Space ι :=
  (mask hG).comp ((raw v m B).comp (mask hG))

theorem step_apply (f : Space ι) :
    step v m hG B f = mask hG (raw v m B (mask hG f)) := rfl

theorem raw_apply (f : Space ι) : raw v m B f =
    (1 - (∑ i, v i) / clock v) • f +
    ∑ i, (v i / (2 * clock v)) • (reflectedPair v m B i f) := by
  simp [raw, ContinuousLinearMap.sum_apply]

theorem pair_apply (i : ι) (f : Space ι) : reflectedPair v m B i f =
    move (Pi.single i B⁻¹) f + move (-(Pi.single i B⁻¹)) f +
    Real.exp (-(m i/v i)*B⁻¹) • (mask (wall_meas i B⁻¹) f) := rfl

theorem supported_mask (f : Space ι) : supported G (mask hG f) := by
  filter_upwards [mask_ae hG f] with x hx
  exact fun h => by rw [hx,indicator_of_notMem h]

theorem supported_step (f : Space ι) : supported G (step v m hG B f) :=
  supported_mask hG _

theorem symmetric_pair (i : ι) (f g : Space ι) :
    ⟪reflectedPair v m B i f,g⟫ = ⟪f,reflectedPair v m B i g⟫ := by
  rw [pair_apply,pair_apply,inner_add_left,inner_add_left,inner_add_right,inner_add_right,
    real_inner_smul_left,real_inner_smul_right,symmetric_mask,move_adj,move_adj,neg_neg,add_comm
      ⟪f,move (-(Pi.single i B⁻¹)) g⟫]

theorem symmetric_raw (f g : Space ι) :
    ⟪raw v m B f,g⟫ = ⟪f,raw v m B g⟫ := by
  simp only [raw_apply,inner_add_left,inner_add_right,sum_inner,inner_sum,
    real_inner_smul_left,real_inner_smul_right,symmetric_pair]

theorem symmetric_step (f g : Space ι) :
    ⟪step v m hG B f,g⟫ = ⟪f,step v m hG B g⟫ := by
  rw [step_apply,step_apply,symmetric_mask,symmetric_raw,symmetric_mask]

theorem mask_self (f : Space ι) : ⟪mask hG f,f⟫ = ‖mask hG f‖^2 := by
  rw [← real_inner_self_eq_norm_sq,← symmetric_mask]
  rw [(mask_iff hG _).mpr (supported_mask hG f)]

theorem pair_lower (i : ι) (f : Space ι) :
    -2*‖f‖^2 ≤ ⟪reflectedPair v m B i f,f⟫ := by
  have hh (a : ι → ℝ) : -‖f‖^2 ≤ ⟪move a f,f⟫ := by
    have hu := real_inner_le_norm (-(move a f)) f
    rw [inner_neg_left,norm_neg,move_norm] at hu
    linarith
  rw [pair_apply,inner_add_left,inner_add_left,real_inner_smul_left,mask_self]
  linarith [hh (Pi.single i B⁻¹),hh (-(Pi.single i B⁻¹)),mul_nonneg
    (Real.exp_pos (-(m i/v i)*B⁻¹)).le (sq_nonneg ‖mask (wall_meas i B⁻¹) f‖)]

theorem clock_pos (hv : ∀ i, 0 < v i) : 0 < clock v := by
  have h := Finset.sum_nonneg (s := Finset.univ) fun i _ => (hv i).le
  unfold clock
  positivity

theorem raw_lower (hv : ∀ i, 0 < v i) (f : Space ι) :
    ‖f‖^2/(1+∑ i, v i) ≤ ⟪raw v m B f,f⟫ := by
  have hc := clock_pos v hv
  rw [raw_apply,inner_add_left,sum_inner,real_inner_smul_left,real_inner_self_eq_norm_sq]
  simp only [real_inner_smul_left]
  refine le_trans ?_ (add_le_add le_rfl (Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    mul_le_mul_of_nonneg_left (pair_lower v m B i f)
      (div_nonneg (hv i).le (by positivity : 0 ≤ 2*clock v))))
  have h : 0 < 1+∑ i, v i := by unfold clock at hc; linarith
  simp only [div_eq_mul_inv,← Finset.sum_mul]
  unfold clock
  field_simp
  linarith

theorem positive_step (hv : ∀ i, 0 < v i) (f : Space ι) :
    0 ≤ ⟪step v m hG B f,f⟫ := by
  rw [step_apply,symmetric_mask]
  refine le_trans ?_ (raw_lower v m B hv (mask hG f))
  exact div_nonneg (sq_nonneg _) (add_nonneg zero_le_one
    (Finset.sum_nonneg fun i _ => (hv i).le))



theorem holding_nn (hv : ∀ i, 0 < v i) : 0 ≤ 1 - (∑ i, v i) / clock v := by
  rw [sub_nonneg,div_le_one (clock_pos v hv)]
  unfold clock
  linarith [Finset.sum_nonneg (s := Finset.univ) fun i _ => (hv i).le]

theorem mask_nn {f : Space ι} (hf : 0 ≤ f) : 0 ≤ mask hG f := by
  apply (Lp.coeFn_nonneg _).mp
  filter_upwards [mask_ae hG f,(Lp.coeFn_nonneg _).mpr hf] with x hx h'
  change 0 ≤ f x at h'
  by_cases h : x ∈ G <;> simp [hx,h,h']

theorem move_nn (a : ι → ℝ) {f : Space ι} (hf : 0 ≤ f) : 0 ≤ move a f := by
  apply (Lp.coeFn_nonneg _).mp
  filter_upwards [move_ae a f,ae_add a ((Lp.coeFn_nonneg _).mpr hf)] with x hx h'
  rw [hx]
  exact h'

theorem smul_nn {c : ℝ} {f : Space ι} (hc : 0 ≤ c) (hf : 0 ≤ f) : 0 ≤ c • f := by
  apply (Lp.coeFn_nonneg _).mp
  filter_upwards [Lp.coeFn_smul c f,(Lp.coeFn_nonneg _).mpr hf] with x hx h'
  rw [hx]
  exact mul_nonneg hc h'

theorem pair_nn (i : ι) {f : Space ι} (hf : 0 ≤ f) :
    0 ≤ reflectedPair v m B i f := by
  rw [pair_apply]
  exact add_nonneg (add_nonneg (move_nn _ hf) (move_nn _ hf))
    (smul_nn (Real.exp_pos _).le (mask_nn _ hf))

theorem step_nn (hv : ∀ i, 0 < v i) {f : Space ι} (hf : 0 ≤ f) :
    0 ≤ step v m hG B f := by
  rw [step_apply,raw_apply]
  have hc := clock_pos v hv
  refine mask_nn _ (add_nonneg (smul_nn (holding_nn v hv) (mask_nn _ hf))
    (Finset.sum_nonneg fun i _ => ?_))
  exact smul_nn (div_nonneg (hv i).le (by positivity)) (pair_nn _ _ _ _ (mask_nn _ hf))

theorem monotone_step (hv : ∀ i, 0 < v i) : Monotone (step v m hG B) := by
  intro f g h
  have hh := step_nn v m hG B hv (sub_nonneg.mpr h)
  rwa [map_sub,sub_nonneg] at hh


end RenewableSelfRevision.TraceOperator


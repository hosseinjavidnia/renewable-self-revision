import RenewableSelfRevision.Remote.Range
import RenewableSelfRevision.Remote.Cost

noncomputable section
namespace RenewableSelfRevision.Remote.Killed
open Markov Markov.Law RobinPass Real Set Filter Topology MeasureTheory
open scoped Classical

variable {a r p ε σ T : ℝ}

theorem finite_union (hs : 0 < σ) (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 0 < T → (Wiener.window L T).real (rangeEvent σ T) ≤
      C * exp (-(cost σ (circumscribe 1 ε))*T) := by
  obtain ⟨S,hS,h⟩ := cover he
  have hd : 0 < wider 1 ε := by unfold wider; positivity
  obtain ⟨C,hC,hc⟩ := open_mass hs hd he
  refine ⟨(S.card+1)*C,by positivity,fun T ht => ?_⟩
  let A := fun y => interiorBox σ (y+ε) (wider 1 ε) T
  have hu : (Wiener.window L T).real (rangeEvent σ T) ≤
      (Wiener.window L T).real (⋃ y ∈ S, A y) := by
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [Wiener.window_start L ht.le] with w hw
    exact h σ T w ⟨_,hw⟩
  refine (hu.trans (measureReal_biUnion_finset_le S A)).trans ?_
  refine (Finset.sum_le_sum (g:=fun _ => C * exp (-(cost σ (circumscribe 1 ε))*T))
    (fun y hy => hc _ ht _ ⟨by linarith [(hS _ hy).1],
      by unfold wider; linarith [(hS _ hy).2]⟩)).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul,←mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by linarith) hC.le) (exp_pos _).le

theorem range_rate (hs : 0 < σ) :
    Tendsto (fun T => -log ((Wiener.window L T).real (rangeEvent σ T))/T)
      atTop (𝓝 (σ^2*π^2/2)) := by
  have he : σ^2*π^2/2 = cost σ 1 := by simp [cost]
  rw [he]
  refine squeeze one_pos σ ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1/2)] with ε he
    have hd : 0 < 1-2*ε := by linarith [he.2]
    have hx : (1-2*ε)/2 ∈ Ioo (0:ℝ) (1-2*ε) := ⟨by linarith,by linarith⟩
    exact ⟨_,phi_positive hx,fun T ht =>
      (closed_mass hs hd ht (Ioo_subset_Icc_self hx)).trans
        (measureReal_mono (contained (by linarith [he.1]) _ _ _))⟩
  filter_upwards [Ioo_mem_nhdsGT one_pos] with ε he using finite_union hs he.1

theorem opposite_chi (hs : 0 < σ) : Service.chi (pair σ) L = σ^2*π^2/2 := by
  apply tendsto_nhds_unique (Service.chi_limit _ _)
  refine (range_rate hs).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with T ht
  rw [range_mass σ ht.le]

theorem check_swap (ha : 0 < a) (hr : 0 < r) (hp : 0 < p) (hp' : p < 1) (s : Bool) :
    Tendsto (fun B : ℕ => (B:ℝ)^2*log (r / renewal a r p s B)) atTop
      (𝓝 (Service.chi (pair (√((1-p)/p))) L)) := by
  have hv := div_pos (sub_pos.mpr hp') hp
  rw [opposite_chi (sqrt_pos_of_pos hv),sq_sqrt hv.le,
    show (1-p)/p*π^2/2 = π^2/2*((1-p)/p) by ring]
  exact swap_cost ha hr hp hp' s

end RenewableSelfRevision.Remote.Killed

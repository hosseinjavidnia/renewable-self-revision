import RenewableSelfRevision.Hardware.Counter
import RenewableSelfRevision.Hardware.Growth
import RenewableSelfRevision.Hardware.Coverage

open Real Set MeasureTheory Filter Topology
noncomputable section
namespace RenewableSelfRevision.Hardware.Lane

theorem polylog (d : ℕ) (C : ℝ) :
    Tendsto (fun w : ℝ => C*(1+log w)^d/w) atTop (𝓝 0) := by
  have h := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero d).comp
    (tendsto_atTop_add_const_left _ 1 tendsto_log_atTop)).const_mul (C*exp 1)
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with w hw
  dsimp only [Function.comp_apply]
  rw [exp_neg,exp_add,exp_log hw]
  field_simp

def volume (L : ℝ) := L^2*(1+log L)
def cap (K : ℕ) := 1000*K+998

theorem funded (C : ℝ) (hc : 0 < C) (d : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ L : ℝ, 1 ≤ L →
      let K := ⌈D*volume L⌉₊
      let W := cap K
      (W+2)%1000 = 0 ∧ 10*K+14 ≤ W ∧
      (W:ℝ) ≤ (1000*D+1998)*volume L ∧
      C*volume L + C*(1+log W)^d < K ∧
      (K:ℝ) < 0.04*W ∧ 2*((W:ℝ)+2)/1000+0.04*W < W := by
  obtain ⟨b,hb⟩ := eventually_atTop.1 ((polylog d C).eventually
    (gt_mem_nhds (by norm_num : (0:ℝ) < 1/10000)))
  let D := max 1 (max b (2*C+1))
  have hd : 1 ≤ D := le_max_left .. 
  have hd' : b ≤ D := le_trans (le_max_left ..) (le_max_right ..)
  have hd'' : 2*C+1 ≤ D := le_trans (le_max_right ..) (le_max_right ..)
  refine ⟨D, by linarith,?_⟩
  intro L hL K W
  have hv : 1 ≤ volume L := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hL)
    (by linarith [log_nonneg hL])
  have hg := one_le_mul_of_one_le_of_one_le hd hv
  have hk : D*volume L ≤ K := Nat.le_ceil _
  have hu : (K:ℝ) < D*volume L+1 := Nat.ceil_lt_add_one (by linarith)
  have hw : (W:ℝ) = 1000*K+998 := by unfold W cap;push_cast;ring
  have h1 : (1:ℝ) ≤ K := hg.trans hk
  have h2 : (0:ℝ) < W := by linarith
  have h3 := (div_lt_iff₀ h2).mp (hb W (by
    linarith [mul_le_mul_of_nonneg_left hv (show 0 ≤ D by linarith)]))
  refine ⟨by unfold W cap;omega,by unfold W cap;omega,by linarith,?_,by linarith,by linarith⟩
  linarith [mul_le_mul_of_nonneg_right hd'' (show 0 ≤ volume L by linarith)]

theorem timed {t b d : ℝ} (ht : 0 < t) (hb : 0 < b) (hd : 0 < d) (N : ℕ) :
    ∃ step leak hazard : ℝ, 0 < step ∧ 0 < leak ∧ 0 < hazard ∧
      (N:ℝ)*step < t/2 ∧ leak*t < b/2 ∧ hazard*t ∈ Ioo (d/128) (d/64) := by
  refine ⟨t/(4*(N+1:ℝ)), b/(4*t),3*d/(256*t), by positivity, by positivity, by positivity,
    ?_,?_,?_⟩
  · field_simp
    linarith
  · field_simp;linarith
  constructor <;> field_simp <;> linarith

theorem fill_rate {z t r : ℝ} {N J : ℕ} (hz : 0 < z) (ht : 0 < t)
    (hn : 0 < N) (hj : 0 < J)
    (hr : N*log (2*J*N/z)/t < r) :
    J*N*exp (-(r*t/N)) < z/2 := by
  have hn' : 0 < (N:ℝ) := by exact_mod_cast hn
  have he := (log_lt_iff_lt_exp (show 0 < 2*J*N/z by positivity)).mp
    (show log (2*J*N/z) < r*t/N from
      (lt_div_iff₀ hn').mpr (by linarith [(div_lt_iff₀ ht).mp hr]))
  rw [exp_neg,←div_eq_mul_inv,div_lt_div_iff₀ (exp_pos _) (by norm_num)]
  linarith [(div_lt_iff₀ hz).mp he]

theorem attempts {p z : ℝ} (hp : p ∈ Ioc (0:ℝ) 1) (hz : 0 < z) :
    ∃ j M : ℕ, 0 < j ∧ 0 < M ∧ (1-p)^j < z ∧ 1/(M:ℝ) < z := by
  obtain ⟨j,hj,h⟩ := ((eventually_gt_atTop (0:ℕ)).and
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hp.2)
      (by linarith [hp.1])).eventually (gt_mem_nhds hz))).exists
  obtain ⟨M,hm⟩ := exists_nat_gt (1/z)
  have hm' : (0:ℝ) < M := lt_trans (by positivity) hm
  exact ⟨j,M,hj,by exact_mod_cast hm',h,(div_lt_iff₀ hm').mpr (by
    linarith [(div_lt_iff₀ hz).mp hm])⟩

end RenewableSelfRevision.Hardware.Lane

namespace RenewableSelfRevision.Hardware.Lane

theorem jump_groups {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {z t r : ℝ} {N J : ℕ} (hz : 0 < z) (ht : 0 < t)
    (hn : 0 < N) (hj : 0 < J)
    (hr : N*log (2*J*N/z)/t < r)
    (failure fault : Set Ω) (late : Fin J → Fin N → Set Ω)
    (hb : failure ⊆ fault ∪ ⋃ j, ⋃ i, late j i)
    (hf : μ.real fault ≤ z/2)
    (h : ∀ j i, μ.real (late j i) ≤ exp (-(r*t/N))) :
    μ.real failure < z := by
  have he (j) : μ.real (⋃ i, late j i) ≤ N*exp (-(r*t/N)) := by
    refine (measureReal_iUnion_fintype_le _).trans ((Finset.sum_le_sum
      (fun i _ => h j i)).trans_eq ?_)
    simp
  have hu : μ.real (⋃ j, ⋃ i, late j i) ≤ J*N*exp (-(r*t/N)) := by
    refine (measureReal_iUnion_fintype_le _).trans ((Finset.sum_le_sum
      (fun j _ => he j)).trans_eq ?_)
    simp [mul_assoc]
  exact ((measureReal_mono hb).trans (measureReal_union_le _ _)).trans_lt (by
    linarith [fill_rate hz ht hn hj hr])

theorem retry {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (good : ℕ → Set Ω) (hm : ∀ i, MeasurableSet (good i)) {p z : ℝ}
    (hp : p ∈ Ioc (0:ℝ) 1) (hz : 0 < z)
    (h : ∀ i, 0 < remain μ good i → p ≤ hazard μ good i) :
    ∃ j M : ℕ, 0 < j ∧ 0 < M ∧ 1-z < μ.real (⋃ i ∈ Finset.range j, good i) ∧
      1/(M:ℝ) < z := by
  obtain ⟨j,M,hj,hM,he,hg⟩ := attempts hp hz
  exact ⟨j,M,hj,hM,(sub_lt_sub_left he 1).trans_le
    (sufficient μ good hm j ⟨hp.1.le,hp.2⟩ fun i _ => h i),hg⟩

end RenewableSelfRevision.Hardware.Lane

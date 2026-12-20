import RenewableSelfRevision.Kinetic.First

noncomputable section
namespace RenewableSelfRevision.Kinetic
open Learning Predictor First Set Real Filter Topology

variable {k b h p q t : ℝ}

def inferRate (b p : ℝ) := b*p/(1-p)
def transfer (b h t p : ℝ) := if p = 1 then 1 else repair (inferRate b p) h t

theorem mark_range (hk : 0 ≤ k) (hb : 0 < b) : mark k b ∈ Ico (0:ℝ) 1 :=
  ⟨div_nonneg hk (by positivity),(div_lt_one (by positivity : 0 < k+b)).mpr (by linarith)⟩

theorem inversion (hk : 0 ≤ k) (hb : 0 < b) : inferRate b (mark k b) = k := by
  have he := sub_pos.mpr (mark_range hk hb).2
  rw [inferRate,div_eq_iff he.ne',mark]
  field_simp
  ring

theorem installed (hk : 0 ≤ k) (hb : 0 < b) (h t : ℝ) :
    transfer b h t (mark k b) = repair k h t := by
  rw [transfer,if_neg (mark_range hk hb).2.ne,inversion hk hb]

theorem formula (hp : p ∈ Ico (0:ℝ) 1) (hb : 0 < b) (hh : 0 < h) (t : ℝ) :
    transfer b h t p = b*p/(b*p+h*(1-p)) * (1-exp (-(t*(h+b*p/(1-p))))) := by
  have hp0 := hp.1
  have he := sub_pos.mpr hp.2
  have hr : 0 ≤ inferRate b p := by unfold inferRate; positivity
  rw [transfer,if_neg hp.2.ne,repair_eq _ _ _ (by positivity),inferRate,
    add_comm (b*p/(1-p)) h,mul_comm (h+_)]
  congr 1
  field_simp
  ring

theorem limiting (hb : 0 < b) (hh : 0 ≤ h) (ht : 0 < t) :
    Tendsto (transfer b h t) (𝓝[<] 1) (𝓝 1) := by
  have hx : Tendsto (fun p : ℝ => p) (𝓝[<] 1) (𝓝 1) := tendsto_nhdsWithin_of_tendsto_nhds
    tendsto_id
  have hy : Tendsto (fun p : ℝ => 1-p) (𝓝[<] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using hx.const_sub 1,?_⟩
    filter_upwards [self_mem_nhdsWithin] with x hx using sub_pos.mpr (show x < 1 from hx)
  have hd := Tendsto.pos_mul_atTop (mul_pos hb one_pos) (hx.const_mul b)
    (tendsto_inv_nhdsGT_zero.comp hy)
  refine ((repair_large hh ht).comp hd).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  simp only [Function.comp_apply,transfer,if_neg (show x < 1 from hx).ne,inferRate,div_eq_mul_inv]

theorem strict (hb : 0 < b) (hh : 0 ≤ h) (ht : 0 < t) :
    StrictMonoOn (transfer b h t) (Icc 0 1) := by
  intro p hp q hq h
  have hp' := h.trans_le hq.2
  have hi : 0 ≤ inferRate b p := div_nonneg (mul_nonneg hb.le hp.1) (sub_pos.mpr hp').le
  rw [transfer,transfer,if_neg hp'.ne]
  rcases hq.2.eq_or_lt with he|he
  · rw [if_pos he]
    rcases hi.eq_or_lt with hu|hu
    · rw [←hu,repair_zero]
      exact zero_lt_one
    exact (repair_range hu hh ht).2
  rw [if_neg he.ne]
  apply repair_strict hi hh ht
  rw [inferRate,inferRate,div_lt_div_iff₀ (sub_pos.mpr hp') (sub_pos.mpr he)]
  linarith [mul_lt_mul_of_pos_left h hb]

theorem interval {l u : ℝ} (hk : 0 ≤ k) (hb : 0 < b) (hh : 0 ≤ h) (ht : 0 < t)
    (hl : 0 ≤ l) (hu : u ≤ 1) (hp : mark k b ∈ Icc l u) :
    repair k h t ∈ Icc (transfer b h t l) (transfer b h t u) := by
  have hm := (strict hb hh ht).monotoneOn
  have hj : mark k b ∈ Icc (0:ℝ) 1 := ⟨(mark_range hk hb).1,(mark_range hk hb).2.le⟩
  rw [←installed hk hb]
  exact ⟨hm ⟨hl,hp.1.trans hj.2⟩ hj hp.1, hm hj ⟨hj.1.trans hp.2,hu⟩ hp.2⟩

end RenewableSelfRevision.Kinetic

import RenewableSelfRevision.HistoricalFormation.Floquet

noncomputable section
namespace RenewableSelfRevision.HistoricalFormation.Floquet
open Real Filter Topology Set

def R (h q : ℝ) := √(h^2+q^2)
def growth (m h q H : ℝ) := m - q + f (q/R h q) (R h q*H)/H

variable {h q H : ℝ} (hh : 0 < h) (hq : 0 < q)
include hh hq

theorem radius : q < R h q ∧ R h q ≤ q + h^2/q := by
  have he : (R h q)^2 = h^2+q^2 := sq_sqrt (by positivity)
  have hp : 0 ≤ R h q := sqrt_nonneg _
  have hx : q < R h q := by nlinarith
  refine ⟨hx,?_⟩
  have hu : (R h q-q)*q ≤ h^2 := by nlinarith
  linarith [(le_div_iff₀ hq).mpr hu]

theorem shape : q/R h q ∈ Ioo (0:ℝ) 1 :=
  ⟨div_pos hq (hq.trans (radius hh hq).1), (div_lt_one (hq.trans (radius hh hq).1)).mpr
    (radius hh hq).1⟩

theorem scale (m H : ℝ) :
    growth m h q H = m-q+R h q * (f (q/R h q) (R h q*H)/(R h q*H)) := by
  rw [growth,← mul_div_assoc, mul_div_mul_left _ _ (hq.trans (radius hh hq).1).ne']

theorem strict (m : ℝ) : StrictMonoOn (growth m h q) (Ioi 0) := by
  have hp := hq.trans (radius hh hq).1
  intro x hx y _ hxy
  rw [scale hh hq,scale hh hq]
  exact add_lt_add_left (mul_lt_mul_of_pos_left
    (increasing (shape hh hq) (mul_pos hp hx) (mul_lt_mul_of_pos_left hxy hp)) hp) _

theorem growthBand (m : ℝ) (hH : 0 < H) :
    m < growth m h q H ∧ growth m h q H < m-q+R h q := by
  have hp := hq.trans (radius hh hq).1
  obtain ⟨hl,hu⟩ := between (shape hh hq) (mul_pos hp hH)
  have h1 := mul_lt_mul_of_pos_left hl hp
  rw [mul_div_cancel₀ _ hp.ne'] at h1
  rw [scale hh hq]
  constructor <;> nlinarith

theorem diagram (m : ℝ) : Tendsto (growth m h q) (𝓝[>] 0) (𝓝 m) ∧
    Tendsto (growth m h q) atTop (𝓝 (m-q+R h q)) := by
  have hp := hq.trans (radius hh hq).1
  have he : growth m h q = _ := funext (scale hh hq m)
  rw [he]
  have hl : Tendsto (fun x => R h q * x) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using ((continuous_const.mul continuous_id).tendsto (0:ℝ)).mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact mul_pos hp hx
  have hu : Tendsto (fun x => R h q * x) atTop atTop := tendsto_id.const_mul_atTop hp
  constructor
  · have hh' := (((near (q/R h q)).comp hl).const_mul (R h q)).const_add (m-q)
    rw [mul_div_cancel₀ _ hp.ne',sub_add_cancel] at hh'
    exact hh'
  · simpa using (((far (shape hh hq)).comp hu).const_mul (R h q)).const_add (m-q)

theorem critical {m : ℝ} (hm : m < 0) (hp : 0 < m-q+R h q) :
    ∃! H : ℝ, 0 < H ∧ growth m h q H = 0 := by
  obtain ⟨hl,hu⟩ := diagram hh hq m
  obtain ⟨a,ha,ha'⟩ := (eventually_mem_nhdsWithin.and (hl.eventually_lt_const hm)).exists
  obtain ⟨b,hb,hb'⟩ := ((eventually_gt_atTop a).and (hu.eventually_const_lt hp)).exists
  have hc : ContinuousOn (growth m h q) (Icc a b) := by
    intro x hx
    have hx' : 0 < x := lt_of_lt_of_le ha hx.1
    unfold growth f
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := exact hx'.ne')
  obtain ⟨x,hx,hx'⟩ := intermediate_value_Icc hb.le hc ⟨ha'.le,hb'.le⟩
  have hx0 : 0 < x := lt_of_lt_of_le ha hx.1
  refine ⟨x,⟨hx0,hx'⟩,fun y hy => ?_⟩
  exact (strict hh hq m).injOn hy.1 hx0 (hy.2.trans hx'.symm)

omit hq in
theorem fast (m : ℝ) (hH : 0 < H) : Tendsto (fun q => growth m h q H) atTop (𝓝 m) := by
  have he := (tendsto_const_nhds (x := h^2) |>.div_atTop (tendsto_id (α := ℝ))).const_add m
  rw [add_zero] at he
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    exact (growthBand hh hx m hH).1.le
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  simp only [id_eq]
  linarith [(growthBand hh hx m hH).2,(radius hh hx).2]

omit hq in
theorem slow (m H : ℝ) : Tendsto (fun q => growth m h q H) (𝓝[>] 0) (𝓝 m) := by
  have hc : ContinuousAt (fun q => growth m h q H) 0 := by
    unfold growth f R
    fun_prop (disch := positivity)
  have hv := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  simpa [growth,f] using hv

end RenewableSelfRevision.HistoricalFormation.Floquet

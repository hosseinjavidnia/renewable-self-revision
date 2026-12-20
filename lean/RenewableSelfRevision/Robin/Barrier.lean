import RenewableSelfRevision.Robin.Mode

noncomputable section
namespace RenewableSelfRevision.Robin.Mode
open Filter Real Topology Set

variable {a u : ℝ} (m : Mode a u)

theorem cs : Continuous m.s := continuous_iff_continuousAt.mpr fun t => (m.deriv t).continuousAt

def shape (b t x : ℝ) := exp (-b*x)*m.s (t-x)
def slope0 (b t : ℝ) := -m.v t - b*m.s t

theorem at_zero (b t : ℝ) : m.shape b t 0 = m.s t := by simp [shape]

theorem deriv0 (b t : ℝ) : HasDerivAt (m.shape b t) (m.slope0 b t) 0 := by
  have hd := (((hasDerivAt_id' (0:ℝ)).const_mul (-b)).exp).mul
    ((m.deriv (t-0)).comp 0 ((hasDerivAt_id' (0:ℝ)).const_sub t))
  convert hd using 1
  simp [slope0]
  ring

theorem at_one (b : ℝ) : m.slope0 b 1 = (a-b)*m.s 1 := by rw [slope0,m.bc,sub_mul]

theorem recurrence (b t x N : ℝ) :
    exp (b/N)*m.shape b t (x+1/N) + exp (-b/N)*m.shape b t (x-1/N) =
    2*m.d N*m.shape b t x := by
  simp only [shape,← mul_assoc,← Real.exp_add]
  rw [show b/N + -b*(x+1/N) = -b*x by ring,show -b/N + -b*(x-1/N) = -b*x by ring,
      show t-(x+1/N) = t-x-1/N by ring,show t-(x-1/N) = t-x+1/N by ring,← mul_add,m.avg]
  ring

theorem upper_shift {b : ℝ} (hb : a < b) :
    ∃ t, m.slope0 b t < 0 ∧ ∀ x ∈ Icc 0 1, 0 < m.shape b t x := by
  have hs : Continuous (m.slope0 b) := m.cv.neg.sub (continuous_const.mul m.cs)
  have he := (hs.tendsto 1).eventually_lt_const
    (show m.slope0 b 1 < 0 by rw [m.at_one]; exact mul_neg_of_neg_of_pos (sub_neg.mpr hb) (m.pos 1 ⟨one_pos,le_rfl⟩))
  obtain ⟨d,hd,hd'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (((m.cs.tendsto 1).eventually_const_lt (m.pos 1 ⟨one_pos,le_rfl⟩)).filter_mono
      (nhdsWithin_le_nhds (s := Ioi 1)))
  obtain ⟨t,⟨ht,hd''⟩,ht'⟩ := ((show ∀ᶠ t in 𝓝[>] (1:ℝ), t ∈ Ioo 1 d from
    Ioo_mem_nhdsGT hd).and (he.filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨t,ht',fun x hx => mul_pos (exp_pos _) ?_⟩
  rcases le_or_gt (t-x) 1 with h|h
  · exact m.pos _ ⟨by linarith [hx.2],h⟩
  · exact hd' ⟨h,by linarith [hx.1]⟩

theorem lower_shift {b : ℝ} (hb : b < a) :
    ∃ t, 0 < m.slope0 b t ∧ 0 < m.shape b t 0 ∧ m.shape b t 1 < 0 := by
  have hs : Continuous (m.slope0 b) := m.cv.neg.sub (continuous_const.mul m.cs)
  have he := (hs.tendsto 1).eventually_const_lt
    (show 0 < m.slope0 b 1 by rw [m.at_one]; exact mul_pos (sub_pos.mpr hb) (m.pos 1 ⟨one_pos,le_rfl⟩))
  obtain ⟨d,hd,hd'⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp m.ext
  obtain ⟨t,⟨ht,ht'⟩,hdt,hst⟩ := ((show ∀ᶠ t in 𝓝[<] (1:ℝ), t ∈ Ioo 0 1 from
    Ioo_mem_nhdsLT one_pos).and
    (((eventually_gt_nhds (show d+1 < 1 by linarith [show d < 0 from hd])).and he).filter_mono
      nhdsWithin_le_nhds)).exists
  refine ⟨t,hst,by rw [at_zero]; exact m.pos t ⟨ht,ht'.le⟩,
    mul_neg_of_pos_of_neg (exp_pos _) (hd' ⟨by linarith, by linarith⟩)⟩

end RenewableSelfRevision.Robin.Mode

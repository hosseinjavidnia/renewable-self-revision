import RenewableSelfRevision.HistoricalFieldForward.Estimate
noncomputable section
namespace RenewableSelfRevision.HistoricalFieldForward
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped ENNReal
open HistoricalFieldClosure

namespace Estimate
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {N A : Ω → ℕ → ℝ}
variable (hm : ∀ θ n, Measurable (mgf N A θ n))
    (he : ∀ θ n, (∫⁻ z, mgf N A θ n z ∂μ) = 1)

def radius (j : ℕ) := 1/((j:ℝ)+1)
def near (θ a : ℝ) := θ⁻¹*(exp θ-1)*a + θ

theorem near_limit (d : ℕ → ℝ) (hd : Tendsto d atTop (𝓝 0)) (hn : ∀ j, d j ≠ 0)
    (a : ℝ) : Tendsto (fun j => near (d j) a) atTop (𝓝 a) := by
  have ht : Tendsto d atTop (𝓝[≠] 0) := tendsto_nhdsWithin_iff.mpr ⟨hd,Eventually.of_forall hn⟩
  have h := (((hasDerivAt_iff_tendsto_slope_zero.mp (hasDerivAt_exp 0)).comp ht).mul_const a).add hd
  simpa [Function.comp_def,near] using h

include hm he in
theorem rate {a : ℝ} (ha : ∀ᵐ z ∂μ, Tendsto (fun n => A z n / (n:ℝ)) atTop (𝓝 a)) :
    ∀ᵐ z ∂μ, Tendsto (fun n => N z n / (n:ℝ)) atTop (𝓝 a) := by
  have hp (j) : 0 < radius j := by unfold radius; positivity
  have ht : Tendsto radius atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hn := near_limit (fun j => -radius j) (by simpa using ht.neg)
    (fun j => neg_ne_zero.mpr (hp j).ne') a
  have hu := near_limit radius ht (fun j => (hp j).ne') a
  filter_upwards [ha,ae_all_iff.mpr (fun j => tail hm he _ (hp j).ne'),
    ae_all_iff.mpr (fun j => tail hm he _ (neg_ne_zero.mpr (hp j).ne'))] with z hz hz' hz''
  have hs (θ : ℝ) : Tendsto (fun n => near θ (A z n / (n:ℝ))) atTop (𝓝 (near θ a)) :=
    (hz.const_mul _).add_const _
  have hx (θ b) (h : θ ≠ 0) : θ * near θ b = (exp θ-1)*b + θ^2 := by
    unfold near
    field_simp
  apply tendsto_order.mpr
  constructor
  · intro l hl
    obtain ⟨j,hj⟩ := (hn.eventually_const_lt hl).exists
    filter_upwards [(hs _).eventually_const_lt hj,hz'' j] with n he hn
    rw [← hx _ _ (neg_ne_zero.mpr (hp j).ne')] at hn
    exact he.trans_le (le_of_mul_le_mul_left (by simpa only [neg_mul, neg_le_neg_iff] using hn) (hp j))
  intro u hu'
  obtain ⟨j,hj⟩ := (hu.eventually_lt_const hu').exists
  filter_upwards [(hs _).eventually_lt_const hj,hz' j] with n he hn
  refine lt_of_le_of_lt (le_of_mul_le_mul_left ?_ (hp j)) he
  rwa [hx _ _ (hp j).ne']

end Estimate

end RenewableSelfRevision.HistoricalFieldForward

import RenewableSelfRevision.Reversal.Response

noncomputable section
namespace RenewableSelfRevision.Reversal
open Real Finset Filter Topology Perron Perron.Block Asymptotics
open scoped Classical

theorem quadratic {f : ℝ → ℝ} {a : ℝ} (hf : AnalyticAt ℝ f 0)
    (hz : f 0 = 0) (hd : HasDerivAt f a 0) :
    (fun s => f s - s*a) =O[𝓝 0] fun s => s^2 := by
  obtain ⟨p,hp⟩ := hf
  have he (s : ℝ) : p 1 (fun _ => s) = s*a :=
    DFunLike.congr_fun (hp.hasFDerivAt.unique hd.hasFDerivAt) s
  simpa only [FormalMultilinearSeries.partialSum, sum_range_succ,sum_range_zero,
    hp.coeff_zero, hz,he,zero_add,Real.norm_eq_abs,sq_abs] using hp.isBigO_sub_partialSum_pow 2

theorem linear {f : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) :
    (fun s => f s - f 0) =O[𝓝 0] fun s => s := by
  obtain ⟨p,hp⟩ := hf
  have h := hp.isBigO_sub_partialSum_pow 1
  apply isBigO_norm_right.mp
  simpa only [FormalMultilinearSeries.partialSum,sum_range_succ,sum_range_zero,
    hp.coeff_zero,zero_add,pow_one] using h

namespace Series
variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty S] {P : ℝ → Block S A}
  {J : S → A → ℝ} (o : S) (h : Series P J)
include h

theorem expansion (θ : ℝ) :
    (fun a => θ*a*current P J o a - θ*(a^2*variance P J o 0/2)) =O[𝓝 0] (fun a => a^3) ∧
    (fun a => (θ*a)^2*variance P J o a - θ^2*a^2*variance P J o 0) =O[𝓝 0] (fun a => a^3) := by
  have hm := quadratic (h.regular o).1 (h.equilibrium o) (h.response o)
  have hv := linear (h.regular o).2
  constructor
  · exact (((isBigO_refl (fun a : ℝ => a) _).mul hm).const_mul_left θ).congr
      (fun a => by ring) (fun a => by ring)
  · exact (((isBigO_refl (fun a : ℝ => a^2) _).mul hv).const_mul_left (θ^2)).congr
      (fun a => by ring) (fun a => by ring)

theorem slope : Tendsto (fun a => current P J o a / a) (𝓝[≠] 0) (𝓝 (variance P J o 0/2)) := by
  simpa only [h.equilibrium o,zero_add,sub_zero,smul_eq_mul,← div_eq_inv_mul] using
    (h.response o).tendsto_slope_zero

end Series
end RenewableSelfRevision.Reversal

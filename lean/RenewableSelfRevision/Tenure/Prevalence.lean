import RenewableSelfRevision.Tenure.Improvement

noncomputable section
namespace RenewableSelfRevision.Tenure
open Filter Topology Formation Formation.Prevalence Set
open scoped Classical
variable {q a p u v s M H G K F ε c d : ℝ} {x y w : ℝ → ℝ}

/-- A common material admission a, good mass u, other measured mass v.
Their marginal durations need not have derivatives of the same sign. -/
theorem operational (hu : p*a ≤ u) (hv : v ≤ (1-p)*a)
    (hU : 0 ≤ u) (hV : 0 ≤ v) (hg : 0 ≤ G) (hh : 0 ≤ H)
    (hx : DifferentiableAt ℝ x q) (hy : DifferentiableAt ℝ y q)
    (hx' : G ≤ deriv x q) (hy' : |deriv y q| ≤ H) :
    a*(p*G-(1-p)*H) ≤ deriv (fun z => u*x z + v*y z) q := by
  change _ ≤ deriv ((fun z => u*x z)+(fun z => v*y z)) q
  rw [((hx.hasDerivAt.const_mul u).add (hy.hasDerivAt.const_mul v)).deriv]
  linarith [mul_le_mul_of_nonneg_right hu hg,mul_le_mul_of_nonneg_right hv hh,
    mul_le_mul_of_nonneg_left hx' hU,mul_le_mul_of_nonneg_left (abs_le.mp hy').1 hV]

theorem share_growth (ha : 0 < a) (hv : 0 < v) (hw : v ≤ w q)
    (hx : DifferentiableAt ℝ x q) (hy : DifferentiableAt ℝ w q)
    (h0 : 0 ≤ x q) (h1 : x q ≤ a*M) (hG : 0 < G)
    (hL : a*G ≤ deriv x q) (hH : 0 ≤ H) (hW : deriv w q ≤ H)
    (h : M*H < v*G) :
    0 < deriv (x/w) q := by
  rw [Formation.derivative hx.hasDerivAt hy.hasDerivAt (hv.trans_le hw)]
  exact (mul_le_mul_of_nonneg_left hW h0).trans_lt
    ((mul_le_mul_of_nonneg_right h1 hH).trans_lt
      ((show a*M*H < a*G*v from by linarith [mul_lt_mul_of_pos_left h ha]).trans_le
        (mul_le_mul hL hw hv.le ((mul_pos ha hG).le.trans hL))))

theorem dilution_regime (hc : 0 < c) (hg : 0 < G) (hm : 0 ≤ M) (hH : 0 ≤ H) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ K s : ℝ, 0 < K → 0 ≤ s → s/K < ε → M*(s*H) < c*K*G := by
  have hh : 0 < 1+M*H := by positivity
  refine ⟨c*G/(1+M*H),by positivity,?_⟩
  intro K s hK hs hu
  rw [div_lt_div_iff₀ hK hh] at hu
  linarith

theorem vanishes {ι : Type*} {l : Filter ι} {r b X Y : ι → ℝ}
    (hr : Tendsto (fun i => r i/b i) l (𝓝 0)) (hc : 0 < c)
    (h : ∀ᶠ i in l, 0 < b i ∧ 0 ≤ X i ∧ X i ≤ F*r i ∧ c*b i ≤ Y i) :
    Tendsto (fun i => X i/Y i) l (𝓝 0) := by
  have he := hr.const_mul (F/c)
  rw [mul_zero] at he
  refine squeeze_zero' ?_ ?_ he
  · filter_upwards [h] with i hi
    exact div_nonneg hi.2.1 ((mul_pos hc hi.1).le.trans hi.2.2.2)
  filter_upwards [h] with i hi
  rw [div_mul_div_comm]
  exact div_le_div₀ (hi.2.1.trans hi.2.2.1) hi.2.2.1 (mul_pos hc hi.1) hi.2.2.2

theorem receipt_threshold :
    (0.0001:ℝ)*(0.99*0.820)/(1-0.99*0.820)^2 <
      0.9999*0.99^2*0.999^2*0.79*(0.79-0.420) ∧
    (0.0001:ℝ)*(0.99*0.951)/(1-0.99*0.951)^2 <
      0.9999*0.99^2*0.999^2*0.91*(0.91-0.501) ∧
    (1-0.0001/3:ℝ)^3 > 0.9999 := by norm_num

end RenewableSelfRevision.Tenure

import RenewableSelfRevision.Energy.Data
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
/-! Variational limit of the tilted discrete energy. Each reflecting
stay carries the exponential price of the attempted outward step. -/
noncomputable section
namespace RenewableSelfRevision.Energy
open Set Filter Topology MeasureTheory Real
open scoped RealInnerProductSpace Classical

variable {ι I : Type*} [Fintype ι] {G : Set (ι → ℝ)}
  {l : Filter I} {K : ℝ} {v : ι → ℝ} (m : ι → ℝ)

def gradients (h : ℝ) (f : Space ι) (i : ι) := (coord i).slope h f
def strips (h : ℝ) (f : Space ι) (i : ι) := (coord i).strip h f

def charge (v m : ι → ℝ) (h : ℝ) (i : ι) :=
  v i/2 * (h⁻¹*(1-exp (-(m i/v i)*h)))

def discrete (v m : ι → ℝ) (h : ℝ) (f : Space ι) :=
  energy v (gradients h f) + ∑ i, charge v m h i * strips h f i

def bill (v m : ι → ℝ) (f : Trial G) :=
  cost v f + (∑ i, m i * surface f i)/2

omit [Fintype ι] in
theorem quote (hv : ∀ i, 0 < v i) (j : ι) :
    Tendsto (fun h => charge v m h j) (𝓝[>] (0:ℝ)) (𝓝 (m j/2)) := by
  let c := -(m j/v j)
  have he : HasDerivAt (fun h => 1-exp (c*h)) (-c) (0:ℝ) := by
    simpa using (((hasDerivAt_id' (0:ℝ)).const_mul c).exp.const_sub 1)
  have hl := he.tendsto_slope_zero_right.const_mul (v j/2)
  simp only [zero_add,mul_zero,exp_zero,sub_self,sub_zero,smul_eq_mul] at hl
  have hh : v j/2*(-c) = m j/2 := by unfold c; field_simp [(hv j).ne']
  rw [hh] at hl
  exact hl

theorem step_limit (hv : ∀ i, 0 < v i) (f : Trial G) :
    Tendsto (fun h => discrete v m h f.amp) (𝓝[>] (0:ℝ)) (𝓝 (bill v m f)) := by
  unfold discrete bill cost energy
  rw [Finset.sum_div]
  refine Tendsto.add (tendsto_finset_sum _ (fun i _ =>
    (((coord i).grad_limit (f.deriv i)).norm.pow 2).const_mul _)) ?_
  refine tendsto_finset_sum _ (fun i _ => ?_)
  rw [show m i * surface f i / 2 = m i / 2 * surface f i by ring]
  exact (quote m hv i).mul ((coord i).face_limit (f.deriv i))

theorem discrete_eq (v : ι → ℝ) (B : ℝ) (f : Space ι) :
    discrete v m B⁻¹ f =
    ∑ i, v i/2 * (‖(coord i).slope B⁻¹ f‖^2 +
      B*(1-Real.exp (-(m i/v i)*B⁻¹)) * (coord i).strip B⁻¹ f) := by
  unfold discrete energy gradients charge strips
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [inv_inv]; ring

theorem absorbs {a b d c x : ℝ} (ha : 0 < a) (hc : 0 ≤ c) (hb : |b| ≤ c)
    (hd : 0 ≤ d) (hd' : d ≤ 2*x) :
    a*x^2/2 ≤ a*x^2+b*d + 2*c^2/a := by
  have h1 := (mul_le_mul_of_nonneg_right (abs_le.mp hb).1 hd)
  have h2 := mul_le_mul_of_nonneg_left hd' hc
  have h3 : 2*c*x ≤ a*x^2/2+2*c^2/a := by
    field_simp
    nlinarith [sq_nonneg (a*x-2*c)]
  linarith

theorem coercive (hv : ∀ i, 0 < v i) :
    ∃ C : ℝ, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ f : Space ι, ‖f‖ = 1 →
      energy v (gradients h f) / 2 ≤ discrete v m h f + C := by
  let c := fun j => |m j/2|+1
  have hh : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ j, |charge v m h j| < c j := by
    rw [eventually_all]
    exact fun j => (quote m hv j).abs.eventually_lt_const (lt_add_one _)
  refine ⟨∑ j, 2 * c j ^ 2 / (v j / 2),?_⟩
  filter_upwards [hh,self_mem_nhdsWithin] with h hc hp f hf
  unfold discrete energy gradients strips
  rw [Finset.sum_div,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => absorbs (half_pos (hv i))
    (show 0 ≤ c i by unfold c; positivity) (hc i).le ((coord i).strip_nn (le_of_lt hp) f) ?_
  simpa only [hf,mul_one] using (coord i).strip_le hp f

end RenewableSelfRevision.Energy

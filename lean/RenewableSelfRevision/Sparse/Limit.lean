import RenewableSelfRevision.Sparse.Brackets
import RenewableSelfRevision.Sparse.Boundary

noncomputable section
namespace RenewableSelfRevision.Sparse.Residual
open Finset Matrix Relation Filter Real Set
open scoped Classical Topology

variable {B : ℕ} {l r t : ℝ} {k : ℕ → ℝ}

theorem kernel_anti (B : ℕ) : AntitoneOn (kernelPart B) (domain B) := by
  intro i hi j hj h
  have hh := cos_le_cos_of_nonneg_of_le_pi hi.1.le
    (by linarith [(lengths hj).2.2.2,pi_pos]) h
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (log_le_log (cosine_pos hj) hh)
    (by norm_num)) (sq_nonneg _)

theorem kernel_brackets (ht : t ∈ Ioo (π/2) π) (he : equation t = 0)
    (hk : ∀ B, 0 < B → k B ∈ domain B ∧ score B (k B) = 0)
    (hl : l ∈ Ioo (π/2) t) (hr : r ∈ Ioo t π) :
    ∀ᶠ B in atTop, kernelPart B (angle r B) ≤ kernelPart B (k B) ∧
      kernelPart B (k B) ≤ kernelPart B (angle l B) := by
  filter_upwards [eventually_gt_atTop 0,angle_mem (inside ⟨hl.1,hl.2.trans ht.2⟩),
    angle_mem (inside ⟨ht.1.trans hr.1,hr.2⟩),brackets ht he hk hl hr] with B hB h1 h2 h
  have h3 := (hk B hB).1
  exact ⟨kernel_anti B h3 h2 (((weight_mono hB).lt_iff_lt h3 h2).mp h.2).le,
    kernel_anti B h1 h3 (((weight_mono hB).lt_iff_lt h1 h3).mp h.1).le⟩

theorem optimal_kernel_limit (ht : t ∈ Ioo (π/2) π) (he : equation t = 0)
    (hk : ∀ B, 0 < B → k B ∈ domain B ∧ score B (k B) = 0) :
    Tendsto (fun B => kernelPart B (k B)) atTop (𝓝 (-(t^2))) := by
  have hc : ContinuousAt (fun z : ℝ => -(z^2)) t := by fun_prop
  apply tendsto_order.mpr
  constructor
  · intro x hx
    obtain ⟨l,hl,r,hr,_,_,h1,_⟩ := surround ht hc hx (show -(t^2) < -(t^2)+1 by linarith)
    have h := (kernel_limit (inside ⟨ht.1.trans hr.1,hr.2⟩)).eventually_const_lt h1
    filter_upwards [h,kernel_brackets ht he hk hl hr] with B hB hB'
    exact hB.trans_le hB'.1
  intro y hy
  obtain ⟨l,hl,r,hr,_,h2,_⟩ := surround ht hc (show -(t^2)-1 < -(t^2) by linarith) hy
  have h := (kernel_limit (inside ⟨hl.1,hl.2.trans ht.2⟩)).eventually_lt_const h2
  filter_upwards [h,kernel_brackets ht he hk hl hr] with B hB hB'
  exact hB'.2.trans_lt hB

theorem optimum_limit (ht : t ∈ Ioo (π/2) π) (he : equation t = 0)
    (hk : ∀ B, 0 < B → k B ∈ domain B ∧ score B (k B) = 0) :
    Tendsto (fun B => weight B (k B)) atTop (𝓝 (boundary t)) ∧
    Tendsto (fun B => -objective B (weight B (k B))) atTop (𝓝 (gradient t + boundary t^2/2)) := by
  have hw := weight_limit ht he hk
  obtain ⟨h1,h2,h3⟩ := match_cost ht he
  refine ⟨h1 ▸ hw,?_⟩
  rw [h2,h3,value_eq (inside ht)]
  have hh := (optimal_kernel_limit ht he hk).add (noise_limit (param_pos ht) hw)
  apply hh.neg.congr'
  filter_upwards [eventually_gt_atTop 0] with B hB
  rw [objective,mul_add,rho_eq hB (hk _ hB).1]
  rfl

end RenewableSelfRevision.Sparse.Residual

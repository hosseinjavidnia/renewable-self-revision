import RenewableSelfRevision.Sparse.Tests

noncomputable section
namespace RenewableSelfRevision.Sparse.Residual
open Finset Matrix Relation Filter Real Set
open scoped Classical Topology

variable {t l r : ℝ} {k : ℕ → ℝ}

theorem eventually_lt {f g : ℕ → ℝ} {a b : ℝ} (hf : Tendsto f atTop (𝓝 a))
    (hg : Tendsto g atTop (𝓝 b)) (h : a < b) : ∀ᶠ n in atTop, f n < g n := by
  obtain ⟨x,hx,hx'⟩ := exists_between h
  filter_upwards [hf.eventually_lt_const hx,hg.eventually_const_lt hx'] with n hn hn'
  exact hn.trans hn'

theorem bracket {f : ℝ → ℝ} {a b x y : ℝ} (hf : ConvexOn ℝ univ f) (h1 : a < x) (h2 : x < b)
    (h3 : f x < f a) (h4 : f x < f b) (h5 : f y ≤ f x) : a < y ∧ y < b := by
  constructor
  · by_contra! h
    have hh := hf.le_max_of_mem_segment (mem_univ y) (mem_univ x)
      (z:=a) (by rw [segment_eq_Icc (h.trans h1.le)]; exact ⟨h,h1.le⟩)
    exact h3.not_ge (hh.trans (max_le h5 le_rfl))
  by_contra! h
  have hh := hf.le_max_of_mem_segment (mem_univ x) (mem_univ y)
    (z:=b) (by rw [segment_eq_Icc (h2.le.trans h)]; exact ⟨h2.le,h⟩)
  exact h4.not_ge (hh.trans (max_le le_rfl h5))

theorem brackets (ht : t ∈ Ioo (π/2) π) (he : equation t = 0)
    (hk : ∀ B, 0 < B → k B ∈ domain B ∧ score B (k B) = 0)
    (hl : l ∈ Ioo (π/2) t) (hr : r ∈ Ioo t π) :
    ∀ᶠ B in atTop, trial l B < weight B (k B) ∧ weight B (k B) < trial r B := by
  have hl' : l ∈ Ioo (π/2) π := ⟨hl.1,hl.2.trans ht.2⟩
  have hr' : r ∈ Ioo (π/2) π := ⟨ht.1.trans hr.1,hr.2⟩
  have h1 := Robin.beta_mono (inside hl') (inside ht) hl.2
  have h2 := Robin.beta_mono (inside ht) (inside hr') hr.1
  have h3 := curve_min ht he (Ioo_subset_Ico_self hl') hl.2.ne
  have h4 := curve_min ht he (Ioo_subset_Ico_self hr') hr.1.ne'
  filter_upwards [eventually_gt_atTop 0,
    eventually_lt (trial_limit (inside hl')) (trial_limit (inside ht)) h1,
    eventually_lt (trial_limit (inside ht)) (trial_limit (inside hr')) h2,
    eventually_lt (trial_cost ht) (trial_cost hl') h3,
    eventually_lt (trial_cost ht) (trial_cost hr') h4] with B hB ha hb hc hd
  refine bracket (strict hB).convexOn ha hb hc hd ?_
  by_cases h : trial t B = weight B (k B)
  · rw [h]
  exact (minimum hB (hk _ hB).1 (hk _ hB).2 _ h).le

theorem surround {x y : ℝ} {f : ℝ → ℝ} (ht : t ∈ Ioo (π/2) π) (hf : ContinuousAt f t)
    (hx : x < f t) (hy : f t < y) : ∃ l ∈ Ioo (π/2) t, ∃ r ∈ Ioo t π,
      x < f l ∧ f l < y ∧ x < f r ∧ f r < y := by
  have h : ∀ᶠ z in 𝓝 t, z ∈ Ioo (π/2) π ∧ x < f z ∧ f z < y :=
    (eventually_mem_set.mpr (Ioo_mem_nhds ht.1 ht.2)).and
      ((hf.eventually (lt_mem_nhds hx)).and (hf.eventually (gt_mem_nhds hy)))
  obtain ⟨l,hl,hl'⟩ := ((h.filter_mono (nhdsWithin_le_nhds (s:=Iio t))).and
    (eventually_mem_nhdsWithin)).exists
  obtain ⟨r,hr,hr'⟩ := ((h.filter_mono (nhdsWithin_le_nhds (s:=Ioi t))).and
    (eventually_mem_nhdsWithin)).exists
  exact ⟨l,⟨hl.1.1,hl'⟩,r,⟨hr',hr.1.2⟩,hl.2.1,hl.2.2,hr.2⟩

theorem weight_limit (ht : t ∈ Ioo (π/2) π) (he : equation t = 0)
    (hk : ∀ B, 0 < B → k B ∈ domain B ∧ score B (k B) = 0) :
    Tendsto (fun B => weight B (k B)) atTop (𝓝 (Robin.beta t)) := by
  have hc := (Robin.beta_deriv (inside ht)).continuousAt
  apply tendsto_order.mpr
  constructor
  · intro x hx
    obtain ⟨l,hl,r,hr,h1,_⟩ := surround ht hc hx (show Robin.beta t < Robin.beta t + 1 by linarith)
    have h := (trial_limit (inside ⟨hl.1,hl.2.trans ht.2⟩)).eventually_const_lt h1
    filter_upwards [h,brackets ht he hk hl hr] with B hB hB'
    exact hB.trans hB'.1
  intro y hy
  obtain ⟨l,hl,r,hr,_,_,_,h2⟩ := surround ht hc (show Robin.beta t - 1 < Robin.beta t by linarith) hy
  have h := (trial_limit (inside ⟨ht.1.trans hr.1,hr.2⟩)).eventually_lt_const h2
  filter_upwards [h,brackets ht he hk hl hr] with B hB hB'
  exact hB'.2.trans hB

end RenewableSelfRevision.Sparse.Residual

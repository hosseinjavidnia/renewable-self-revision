import RenewableSelfRevision.Sparse.TwoLines

/-! Continuum interior minimum with no appeal to a numerical search. -/
noncomputable section
namespace RenewableSelfRevision.Sparse.Residual
open Finset Matrix Relation Filter Real Set
open scoped Classical Topology

def equation (k : ℝ) := -cos k * (k-sin k*cos k) - 2*sin k^3
def curve (k : ℝ) := -(k^2) + Robin.beta k ^ 2 / 2
def continuum (z : ℝ) := -Robin.eigen z + z^2/2

variable {k t : ℝ}

theorem inside (h : k ∈ Ioo (π/2) π) : k ∈ Ioo 0 π := ⟨by linarith [pi_pos,h.1],h.2⟩

theorem param_pos (h : k ∈ Ioo (π/2) π) : 0 < Robin.beta k :=
  div_pos (mul_pos_of_neg_of_neg (neg_neg_of_pos (inside h).1)
    (cos_neg_of_pi_div_two_lt_of_lt h.1 (by linarith [h.2,pi_pos])))
    (sin_pos_of_pos_of_lt_pi (inside h).1 h.2)

theorem equation_deriv (k : ℝ) : HasDerivAt equation
    (sin k * (k-sin k*cos k) - 8*cos k*sin k^2) k := by
  have ds := hasDerivAt_sin k
  have dc := hasDerivAt_cos k
  convert ((dc.neg.mul ((hasDerivAt_id' k).sub (ds.mul dc))).sub
    ((ds.pow 3).const_mul 2)) using 1
  norm_num
  linear_combination -cos k * sin_sq_add_cos_sq k

theorem equation_mono : StrictMonoOn equation (Icc (π/2) π) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun k _ =>
    (equation_deriv k).continuousAt.continuousWithinAt)
  rw [interior_Icc]
  intro k hk
  have hp := (inside hk).1
  have hs := sin_pos_of_pos_of_lt_pi hp hk.2
  have hc := cos_neg_of_pi_div_two_lt_of_lt hk.1 (by linarith [pi_pos,hk.2])
  rw [(equation_deriv _).deriv]
  exact sub_pos.mpr ((mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num) hc)
    (sq_pos_of_pos hs)).trans (mul_pos hs (sub_pos.mpr ((mul_neg_of_pos_of_neg hs hc).trans hp))))

theorem solution : ∃! k, k ∈ Ioo (π/2) π ∧ equation k = 0 := by
  have h1 : equation (π/2) < 0 := by norm_num [equation]
  have h2 : 0 < equation π := by simpa [equation] using pi_pos
  obtain ⟨k,⟨hl,hu⟩,he⟩ := intermediate_value_Icc (show π/2 ≤ π by linarith [pi_pos])
    (show ContinuousOn equation _ from fun t _ => (equation_deriv t).continuousAt.continuousWithinAt)
    ⟨h1.le,h2.le⟩
  have hk : k ∈ Ioo (π/2) π :=
    ⟨hl.lt_of_ne (fun h => h1.ne ((congrArg equation h).trans he)),
    hu.lt_of_ne (fun h => h2.ne (he.symm.trans (congrArg equation h)))⟩
  exact ⟨k,⟨hk,he⟩,fun y hy => equation_mono.injOn (Ioo_subset_Icc_self hy.1)
    (Ioo_subset_Icc_self hk) (hy.2.trans he.symm)⟩

theorem curve_deriv (h : k ∈ Ioo 0 π) :
    HasDerivAt curve (k * equation k / sin k^3) k := by
  have hp := sin_pos_of_pos_of_lt_pi h.1 h.2
  convert (((hasDerivAt_id' k).pow 2).neg.add (((Robin.beta_deriv h).pow 2).div_const 2)) using 1
  norm_num [Robin.beta,equation]
  field_simp
  ring

theorem curve_min (ht : t ∈ Ioo (π/2) π) (he : equation t = 0)
    (hk : k ∈ Ico (π/2) π) (hn : k ≠ t) : curve t < curve k := by
  have hc : ContinuousOn curve (Ico (π/2) π) := fun x hx =>
    (curve_deriv ⟨by linarith [hx.1,pi_pos],hx.2⟩).continuousAt.continuousWithinAt
  rcases hn.lt_or_gt with h|h
  · have hh : StrictAntiOn curve (Icc (π/2) t) := by
      apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (hc.mono
        (fun _ hx => ⟨hx.1,hx.2.trans_lt ht.2⟩))
      rw [interior_Icc]
      intro x hx
      have hx' : x ∈ Ioo 0 π := ⟨by linarith [hx.1,pi_pos],hx.2.trans ht.2⟩
      rw [(curve_deriv hx').deriv]
      have hs := (equation_mono ⟨hx.1.le,hx'.2.le⟩ (Ioo_subset_Icc_self ht) hx.2).trans_eq he
      exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hx'.1 hs)
        (pow_pos (sin_pos_of_pos_of_lt_pi hx'.1 hx'.2) _)
    exact hh ⟨hk.1,h.le⟩ ⟨ht.1.le,le_rfl⟩ h
  have hh : StrictMonoOn curve (Ico t π) := by
    apply strictMonoOn_of_deriv_pos (convex_Ico _ _) (hc.mono
      (fun _ hx => ⟨ht.1.le.trans hx.1,hx.2⟩))
    rw [interior_Ico]
    intro x hx
    have hx' := inside (show x ∈ Ioo (π/2) π from ⟨ht.1.trans hx.1,hx.2⟩)
    rw [(curve_deriv hx').deriv]
    have hs := he.symm.trans_lt (equation_mono (Ioo_subset_Icc_self ht)
      ⟨(ht.1.trans hx.1).le,hx'.2.le⟩ hx.1)
    exact div_pos (mul_pos hx'.1 hs) (pow_pos (sin_pos_of_pos_of_lt_pi hx'.1 hx'.2) _)
  exact hh ⟨le_rfl,ht.2⟩ ⟨h.le,hk.2⟩ h

theorem value_eq (hk : k ∈ Ioo 0 π) : continuum (Robin.beta k) = curve k := by
  rw [continuum,Robin.trig_eigen hk,curve]

theorem continuum_min (ht : t ∈ Ioo (π/2) π) (he : equation t = 0) :
    ∀ z ≠ Robin.beta t, continuum (Robin.beta t) < continuum z := by
  intro z hn
  have h0 : Robin.beta (π/2) = 0 := by simp [Robin.beta]
  rw [value_eq (inside ht)]
  rcases lt_or_ge z 0 with hz|hz
  · have hh : π/2 ∈ Ioo 0 π := ⟨by positivity,by linarith [pi_pos]⟩
    refine (curve_min ht he ⟨le_rfl,hh.2⟩ ht.1.ne).trans_le ?_
    rw [←value_eq hh,h0,continuum,continuum]
    linarith [Robin.strictMono_eigen hz,sq_nonneg z]
  obtain ⟨k,hk,rfl⟩ := Robin.exists_trig (show -1 < z by linarith)
  have hl : π/2 ≤ k := by
    by_contra! h
    have hh := Robin.beta_mono hk ⟨by positivity,by linarith [pi_pos]⟩ h
    exact hz.not_gt (hh.trans_eq h0)
  rw [value_eq hk]
  exact curve_min ht he ⟨hl,hk.2⟩ (fun h => hn (congrArg _ h))

end RenewableSelfRevision.Sparse.Residual

import RenewableSelfRevision.Energy.Mix
import RenewableSelfRevision.Energy.Levels

/-! Compactly supported one-sided test functions. -/
noncomputable section
namespace RenewableSelfRevision.Energy
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace Classical
variable {ι : Type*} [Fintype ι] {G : Set (ι → ℝ)}
  {f : Space ι} {u : (ι → ℝ) → ℝ} {a r : ℝ} (i : ι)

theorem slope_ae {h : ℝ} (hh : 0 < h) (hf : ⇑f =ᵐ[volume] u) :
    ⇑((coord i).slope h f) =ᵐ[volume] fun x =>
      if 0 ≤ x then h⁻¹*(u (x + Pi.single i h) - u x) else 0 := by
  filter_upwards [Lp.coeFn_smul h⁻¹ ((coord i).S h f - f),Lp.coeFn_sub ((coord i).S h f) f,
    coord_ae i hh.le f,hf,ae_add (Pi.single i h) hf] with x hs hd he h1 h2
  change (h⁻¹ • ((coord i).S h f - f)) x = _
  rw [hs,Pi.smul_apply,hd,Pi.sub_apply,he,h1,h2]
  split <;> simp

theorem single_norm (h : ℝ) : ‖(Pi.single i h : ι → ℝ)‖ ≤ |h| := by
  apply (pi_norm_le_iff_of_nonneg (abs_nonneg h)).mpr
  intro j
  by_cases hj : j = i
  · subst j; simp
  · simp [Pi.single_eq_of_ne hj]

theorem test_grad (hf : ⇑f =ᵐ[volume] u)
    (hu : ∀ x ∉ cube ι r, u x = 0)
    (hl : ∀ x y, |u x - u y| ≤ ‖x-y‖) :
    ∃ d, (coord i).Grad f d := by
  apply Exists.imp (fun _ h => h.1) ((coord i).exists_grad
    (x:=f) (M:=‖oneOn (cube_compact ι r)‖) ?_)
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hp : 0 < h := hh
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [slope_ae i hp hf,one_ae (cube_compact ι r)] with x he h1
  rw [he,h1]
  split
  next hx =>
    by_cases hc : x ∈ cube ι r
    · rw [indicator_of_mem hc,norm_one,Real.norm_eq_abs,abs_mul,abs_inv,abs_of_pos hp,
        inv_mul_le_iff₀ hp,mul_one]
      exact (hl _ _).trans (by simpa [abs_of_pos hp] using single_norm i h)
    · have h' : x+Pi.single i h ∉ cube ι r :=
        fun h'' => hc ⟨hx,(le_add_of_nonneg_right (axis_nn i hp.le)).trans h''.2⟩
      simp [hc,hu x hc,hu _ h']
  next => exact norm_zero.trans_le (norm_nonneg _)

theorem no_face (ho : G ⊆ quadrant ι) (hf : supported G f)
    (ha : 0 < a) (hs : ∀ᵐ x ∂volume, x i < a → f x = 0)
    {d : Space ι} (hd : (coord i).Grad f d) : Orbit.face f d = 0 := by
  refine tendsto_nhds_unique (strip_limit i (hf.mono ho) hd)
    (tendsto_const_nhds.congr' ?_)
  filter_upwards [Ioo_mem_nhdsGT ha] with t ht
  have h : (∫ x in wall i t, (f x)^2) = 0 := by
    refine integral_eq_zero_of_ae ?_
    apply (ae_restrict_iff' (wall_meas i t)).mpr
    filter_upwards [hs] with x hx h'
    simp [hx ((show x i < t from h').trans ht.2)]
  simp [h]

theorem normalize (hg : supported G f) (hn : 0 ≤ f) (hp : f ≠ 0)
    {d : ι → Space ι} (hd : ∀ j, (coord j).Grad f (d j)) :
    ∃ g : Trial G, g.amp = ‖f‖⁻¹ • f ∧ g.diff = fun j => ‖f‖⁻¹ • d j := by
  let c := ‖f‖⁻¹
  have hs : supported G (c • f) := by
    filter_upwards [hg,Lp.coeFn_smul c f] with x hx he h
    rw [he,Pi.smul_apply,hx h,smul_zero]
  have hu : ‖c • f‖ = 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hp))]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hp)
  have he : ∀ j, (coord j).Grad (c • f) (c • d j) := by
    intro j t ht
    rw [map_smul,map_smul,hd j _ ht,smul_sub]
  have hc : 0 ≤ c • f := by
    rw [← Lp.coeFn_nonneg] at hn ⊢
    filter_upwards [hn,Lp.coeFn_smul c f] with x hx h'
    rw [h',Pi.smul_apply,smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) hx
  exact ⟨⟨_,_,hs,hu,hc,he⟩,rfl,rfl⟩
end RenewableSelfRevision.Energy

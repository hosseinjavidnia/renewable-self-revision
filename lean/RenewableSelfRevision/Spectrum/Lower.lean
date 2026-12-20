import RenewableSelfRevision.Spectrum.Shape

/-! A fixed part of the initial distribution sees at least the survival
from full in the slightly contracted region, at every horizon. -/
noncomputable section
namespace RenewableSelfRevision.Spectrum
open Set Filter Topology MeasureTheory Energy TraceWalk TraceOperator Markov.Law
open scoped RealInnerProductSpace Classical

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
  (D : (κ → ℝ) →L[ℝ] (ι → ℝ)) {v : ι → ℝ} (m : ι → ℝ)
  {G : Set (ι → ℝ)} {γ t B : ℝ} (hv : ∀ i, 0 < v i)
  (hD : Diagonal v D) (hg : Joint.Geometry G γ)

theorem norm_ground {a : ℝ} (ha : 0 < a) (hc : cube ι a ⊆ G) (v : ι → ℝ)
    (hK : IsCompact G) : 0 < ‖ground v m hK‖ := by
  apply norm_pos_iff.mpr
  intro he
  have hh := ground_ae v m hK
  rw [he] at hh
  have hz : (cube ι a : Set (ι → ℝ)) =ᵐ[volume] (∅ : Set (ι → ℝ)) := by
    filter_upwards [hh,Lp.coeFn_zero ℝ 2 (volume : Measure (ι → ℝ))] with x hx hy
    change (x ∈ cube ι a) = (x ∈ (∅ : Set (ι → ℝ)))
    apply propext
    simp only [notMem_empty,iff_false]
    intro h
    rw [hy,indicator_of_mem (hc h)] at hx
    exact (weight_pos v m x).ne hx
  have ht := cube_volume (ι:=ι) ha
  rw [measureReal_def,measure_congr hz,measure_empty,ENNReal.toReal_zero] at ht
  exact lt_irrefl _ ht

omit [DecidableEq κ] in
theorem compare_shape {a r : ℝ} (hr : 0 ≤ r) (hc : cube ι a ⊆ G)
    (hl : ∀ x ∈ cube ι a, r ≤ tilted D v m G t x) {f : Energy.Space ι}
    (hf : ⇑f =ᵐ[volume] shape D v m G t) :
    r * ‖ground v m (cube_compact ι a)‖ ≤ ‖f‖ := by
  rw [← Real.norm_of_nonneg hr,← norm_smul]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [hf,ground_ae v m (cube_compact ι a),
    Lp.coeFn_smul r (ground v m (cube_compact ι a))] with x hx hy hz
  rw [hz,Pi.smul_apply,smul_eq_mul,hy]
  by_cases hh : x ∈ cube ι a
  · rw [indicator_of_mem hh,hx,shape,indicator_of_mem (hc hh),Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg hr (weight_pos v m x).le),Real.norm_eq_abs,mul_comm]
    exact (mul_le_mul_of_nonneg_left (hl x hh) (weight_pos v m x).le).trans (le_abs_self _)
  · simp [indicator_of_notMem hh]

include hg

omit [Fintype ι] in
theorem box : cube ι γ ⊆ G :=
  fun _ hx => hg.down _ hg.box _ hx.1 hx.2

omit [DecidableEq κ] in
theorem shape_lower {a : ℝ} (ha : 0 < a) (ha' : a < 1) (v : ι → ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, ∀ f : Energy.Space ι, ⇑f =ᵐ[volume] shape D v m G t →
      tilted D v m (Upper.dilate a G) t 0 * c ≤ ‖f‖ := by
  let d := (1-a)*γ
  have hd : 0 < d := mul_pos (sub_pos.mpr ha') hg.pos
  have hl : d ≤ γ := mul_le_of_le_one_left hg.pos.le (by linarith)
  refine ⟨_,norm_ground m hd (Subset.refl _) v (cube_compact ι d),?_⟩
  intro t f hf
  have hr : 0 ≤ tilted D v m (Upper.dilate a G) t 0 :=
    mul_nonneg (Real.exp_pos _).le measureReal_nonneg
  exact compare_shape D m hr ((cube_mono hl).trans (box hg))
    (fun x hx => tilted_smaller D v m hg ha ha' hx.2) hf

end RenewableSelfRevision.Spectrum

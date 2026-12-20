import RenewableSelfRevision.Spectrum.Dominate

/-! Continuum limit of the actual weighted survival amplitudes. -/
noncomputable section
namespace RenewableSelfRevision.Spectrum
open Set Filter Topology MeasureTheory Energy TraceWalk TraceOperator Markov.Law
open scoped RealInnerProductSpace Classical

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
  (D : (κ → ℝ) →L[ℝ] (ι → ℝ)) {v : ι → ℝ} (m : ι → ℝ)
  {G : Set (ι → ℝ)} {γ t B : ℝ} (hv : ∀ i, 0 < v i)
  (hD : Diagonal v D) (hg : Joint.Geometry G γ)

def mesh (v m : ι → ℝ) (hK : IsCompact G) (t B : ℝ) : Energy.Space ι :=
  ((step v m hK.measurableSet B)^(horizon (t*clock v) B)) (ground v m hK)

def shape (v m : ι → ℝ) (G : Set (ι → ℝ)) (t : ℝ) :=
  G.indicator (fun x => weight v m x * tilted D v m G t x)

include hv hg

theorem mesh_nn (hB : 0 < B) :
    supported G (mesh v m hg.compact t B) ∧ 0 ≤ mesh v m hg.compact t B := by
  have he := mass_power v m hg.compact hB (fun x hx => hg.nn x hx : G ⊆ quadrant ι)
    (horizon (t*clock v) B)
  constructor
  · filter_upwards [he] with x hx ho
    rw [mesh,hx,mass_out v m _ _ ho,mul_zero]
  · apply (Lp.coeFn_nonneg _).mp
    filter_upwards [he] with x hx
    rw [mesh,hx]
    exact mul_nonneg (weight_pos v m x).le (TraceOperator.mass_nn v m hv _ _)

include hD

theorem shape_limit (ht : 0 ≤ t) :
    ∃ f : Energy.Space ι, ⇑f =ᵐ[volume] shape D v m G t ∧
      Tendsto (fun n : ℕ => mesh v m hg.compact t n) atTop (𝓝 f) := by
  let r := tilted D v m G t 0 + 1
  have hr : tilted D v m G t 0 < r := lt_add_one _
  have hu := uniform_mass D m hv hD hg ht hr
  have hq : G ⊆ quadrant ι := fun x hx => hg.nn x hx
  have hpow : ∀ᵐ x ∂volume, ∀ n : ℕ, 0 < (n:ℝ) →
      mesh v m hg.compact t n x = weight v m x * mass v m G n (horizon (t*clock v) n) x := by
    refine ae_all_iff.mpr fun n => ?_
    by_cases h : 0 < (n:ℝ)
    · filter_upwards [mass_power v m hg.compact h hq (horizon (t*clock v) n)] with x hx _
      exact hx
    · exact Eventually.of_forall fun _ h' => (h h').elim
  have hb : ∀ᶠ n : ℕ in atTop, 0 < (n:ℝ) := tendsto_natCast_atTop_atTop.eventually
    (eventually_gt_atTop (0:ℝ))
  apply dominated _ _ (fun x => r * G.indicator (weight v m) x) ((weight_lp v m hg.compact).const_mul r)
  · have hc := TraceWalk.clock_pos v hv
    have hl := ae_tilted_limit D v m hg hv hD (mul_nonneg ht hc.le)
    rw [mul_div_cancel_right₀ _ hc.ne',ae_restrict_iff' hg.compact.measurableSet] at hl
    filter_upwards [hl,hpow] with x hx he
    by_cases hx' : x ∈ G
    · rw [shape,indicator_of_mem hx']
      refine (((hx hx').comp tendsto_natCast_atTop_atTop).const_mul _).congr' ?_
      filter_upwards [hb] with n hn
      exact (he n hn).symm
    · rw [shape,indicator_of_notMem hx']
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hb] with n hn
      rw [he n hn,mass_out v m _ _ hx',mul_zero]
  · filter_upwards [hb,tendsto_natCast_atTop_atTop.eventually hu] with n hn hM
    filter_upwards [hpow] with x he
    rw [he n hn]
    by_cases hx : x ∈ G
    · have hp := TraceOperator.mass_nn v m (G:=G) (B:=n) hv (horizon (t*clock v) n) x
      have hw := (weight_pos v m x).le
      rw [indicator_of_mem hx,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hw hp),Real.norm_eq_abs,
        mul_comm (weight v m x)]
      exact (mul_le_mul_of_nonneg_right (hM x) hw).trans (le_abs_self _)
    · rw [mass_out v m _ _ hx,mul_zero,norm_zero]
      exact norm_nonneg _

end RenewableSelfRevision.Spectrum

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Order.ConditionallyCompleteLattice.Finset

/-! One-sided sensitivity of the common feed at a tie. -/
set_option autoImplicit false
noncomputable section
namespace RenewableSelfRevision.Sensitivity
open Filter Finset
open scoped Topology Classical
variable {I : Type*} [Fintype I] [Nonempty I] (f : I → ℝ → ℝ) (x : ℝ) (d : I → ℝ)

def envelope (y : ℝ) := univ.sup' univ_nonempty (fun i => f i y)

theorem attained (y : ℝ) : ∃ i, f i y = envelope f y := by
  obtain ⟨i,_,h⟩ := Finset.exists_mem_eq_sup' univ_nonempty (fun i => f i y)
  exact ⟨i,h.symm⟩

theorem bounded (i : I) (y : ℝ) : f i y ≤ envelope f y :=
  Finset.le_sup' (fun i => f i y) (mem_univ i)

theorem active_near (h : ∀ i, HasDerivAt (f i) (d i) x) :
    ∀ᶠ y in 𝓝 x, ∀ i, f i y = envelope f y → f i x = envelope f x := by
  obtain ⟨k,hk⟩ := attained f x
  apply eventually_all.mpr
  intro i
  rcases (bounded f i x).eq_or_lt with he|hl
  · exact Eventually.of_forall fun _ _ => he
  · rw [← hk] at hl
    filter_upwards [(h i).continuousAt.eventually_lt (h k).continuousAt hl] with y hy
    intro he
    exact (hy.not_ge ((bounded f k y).trans_eq he.symm)).elim

theorem right_envelope (h : ∀ i, HasDerivAt (f i) (d i) x) (k : I)
    (hk : f k x = envelope f x) (hd : ∀ i, f i x = envelope f x → d i ≤ d k) :
    HasDerivWithinAt (envelope f) (d k) (Set.Ioi x) x := by
  rw [hasDerivWithinAt_iff_tendsto_slope,show Set.Ioi x \ {x} = Set.Ioi x by ext; simp]
  apply tendsto_order.mpr
  constructor
  · intro a ha
    have hh := (hasDerivAt_iff_tendsto_slope_left_right.mp (h k)).2
    filter_upwards [hh.eventually (lt_mem_nhds ha),self_mem_nhdsWithin] with y hy hx
    apply hy.trans_le
    simp only [slope_fun_def_field,hk]
    exact div_le_div_of_nonneg_right (sub_le_sub_right (bounded f k y) _) (sub_nonneg.mpr hx.le)
  · intro b hb
    have hh (i : I) : ∀ᶠ y in 𝓝[>] x, f i x = envelope f x → slope (f i) x y < b := by
      by_cases hi : f i x = envelope f x
      · exact ((hasDerivAt_iff_tendsto_slope_left_right.mp (h i)).2.eventually
          (gt_mem_nhds ((hd i hi).trans_lt hb))).mono fun _ hs _ => hs
      · exact Eventually.of_forall fun _ hx => (hi hx).elim
    filter_upwards [eventually_all.mpr hh,
      eventually_nhdsWithin_of_eventually_nhds (active_near f x d h)] with y hy hact
    obtain ⟨i,hi⟩ := attained f y
    have he := hact i hi
    have ha := hy i he
    simpa only [slope_fun_def_field,hi,he] using ha

theorem left_envelope (h : ∀ i, HasDerivAt (f i) (d i) x) (k : I)
    (hk : f k x = envelope f x) (hd : ∀ i, f i x = envelope f x → d k ≤ d i) :
    HasDerivWithinAt (envelope f) (d k) (Set.Iio x) x := by
  rw [hasDerivWithinAt_iff_tendsto_slope,show Set.Iio x \ {x} = Set.Iio x by ext; simp]
  apply tendsto_order.mpr
  constructor
  · intro a ha
    have hh (i : I) : ∀ᶠ y in 𝓝[<] x, f i x = envelope f x → a < slope (f i) x y := by
      by_cases hi : f i x = envelope f x
      · exact ((hasDerivAt_iff_tendsto_slope_left_right.mp (h i)).1.eventually
          (lt_mem_nhds (ha.trans_le (hd i hi)))).mono fun _ hs _ => hs
      · exact Eventually.of_forall fun _ hx => (hi hx).elim
    filter_upwards [eventually_all.mpr hh,
      eventually_nhdsWithin_of_eventually_nhds (active_near f x d h)] with y hy hact
    obtain ⟨i,hi⟩ := attained f y
    have he := hact i hi
    have hb := hy i he
    simpa only [slope_fun_def_field,hi,he] using hb
  · intro b hb
    have hh := (hasDerivAt_iff_tendsto_slope_left_right.mp (h k)).1
    filter_upwards [hh.eventually (gt_mem_nhds hb),self_mem_nhdsWithin] with y hy hx
    apply lt_of_le_of_lt _ hy
    simp only [slope_fun_def_field,hk]
    exact div_le_div_of_nonpos_of_le (sub_nonpos.mpr hx.le)
      (sub_le_sub_right (bounded f k y) _)

end RenewableSelfRevision.Sensitivity

import RenewableSelfRevision.Spectrum.Formula

/-! No spectral gap estimate is needed for the observed amplitudes.
Compactness and uniqueness suffice, after proving convergence of costs. -/
noncomputable section
namespace RenewableSelfRevision.Spectrum
open Set Filter Topology MeasureTheory Energy TraceWalk TraceOperator Markov Markov.Law
open scoped RealInnerProductSpace Classical

variable {ι S A E : Type*} [Fintype ι] [Fintype S] [Fintype A]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  (Q : Law S A) (o : S) (Y : S → A → E)
  (ℓ : ι → E →L[ℝ] ℝ) (m : ι → ℝ)
  {G : Set (ι → ℝ)} {γ t a : ℝ} (h : Trace.Independent Q o Y ℓ) (hg : Joint.Geometry G γ)

local notation "v" => Trace.variance Q o Y ℓ
local notation "D" => res Q o Y ℓ

theorem amp_ext {f g : Trial G} (ha : f.amp = g.amp) : f = g := by
  have hd : f.diff = g.diff := by
    funext j
    apply (coord j).grad_unique (f.deriv j)
    rw [ha]
    exact g.deriv j
  cases f; cases g
  simp_all only

def Half (Q : Law S A) (o : S) (Y : S → A → E) (ℓ : ι → E →L[ℝ] ℝ)
    (t : ℝ) (u : Trial G) :=
  ∃ f : Energy.Space ι, ⇑f =ᵐ[volume] shape (res Q o Y ℓ) (Trace.variance Q o Y ℓ) 0 G t ∧
    0 < ‖f‖ ∧ u.amp = unitize f

omit [MeasurableSpace E] [BorelSpace E] in
theorem half_ext {x y : Trial G} (hx : Half Q o Y ℓ t x) (hy : Half Q o Y ℓ t y) : x = y := by
  obtain ⟨f,hf,_,he⟩ := hx
  obtain ⟨g,hg,_,he'⟩ := hy
  rw [show f = g from Lp.ext (hf.trans hg.symm)] at he
  exact amp_ext (he.trans he'.symm)

include hg h

theorem half_exists :
    ∃ U : ℝ → Trial G, ∀ t, 0 < t → Half Q o Y ℓ t (U t) := by
  obtain ⟨_,hc⟩ := prepared Q o Y ℓ 0 h hg (by norm_num : (0:ℝ) < 1/2) (by norm_num)
  refine Classical.axiomOfChoice (β:=fun _ : ℝ => Trial G) (r:=fun t u => 0 < t → Half Q o Y ℓ t u) ?_
  intro t
  by_cases ht : 0 < t
  · obtain ⟨f,hf,hp,u,hu,_⟩ := hc t ht
    exact ⟨u,fun _ => ⟨f,hf,hp,hu⟩⟩
  obtain ⟨f,_⟩ := minimizer Q o Y ℓ h hg
  exact ⟨f,fun ht' => (ht ht').elim⟩

theorem half_cost {U : ℝ → Trial G} (hU : ∀ t, 0 < t → Half Q o Y ℓ t (U t)) :
    Tendsto (fun t => cost v (U t)) atTop (𝓝 (action Q o Y ℓ G 0)) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    apply Eventually.of_forall
    intro t
    have hh := lower_bill Q o Y ℓ 0 h hg (U t)
    simpa [bill] using ha.trans_le hh
  intro b hb
  have hl : Tendsto (fun a : ℝ => action Q o Y ℓ G 0/a^2) (𝓝[<] 1) (𝓝 (action Q o Y ℓ G 0)) := by
    simpa using (tendsto_const_nhds (x:=action Q o Y ℓ G 0)).div
      ((show Tendsto id (𝓝[<] (1:ℝ)) (𝓝 1) from nhdsWithin_le_nhds).pow 2) (by norm_num)
  have hai : ∀ᶠ a : ℝ in 𝓝[<] 1, a ∈ Ioo (0:ℝ) 1 := Ioo_mem_nhdsLT zero_lt_one
  obtain ⟨a,ha,hd⟩ := (Filter.Eventually.and hai (hl.eventually_lt_const hb)).exists
  have hh := action_scale Q o Y ℓ 0 h hg ha.1 ha.2
  rw [smul_zero] at hh
  have hu := hh.trans_lt hd
  obtain ⟨C,hC⟩ := prepared Q o Y ℓ 0 h hg ha.1 ha.2
  have he := (tendsto_id.const_div_atTop C).sub
    (tilted_limit Q o Y ℓ 0 h (contracted hg ha.1 ha.2))
  rw [zero_sub,neg_add,neg_neg,← sub_eq_add_neg] at he
  filter_upwards [he.eventually_lt_const hu,eventually_gt_atTop (0:ℝ)] with t ht ht'
  obtain ⟨f,hf,hp,u,hu',hb'⟩ := hC t ht'
  have he' : U t = u := half_ext Q o Y ℓ (hU t ht') ⟨f,hf,hp,hu'⟩
  rw [he']
  simpa [bill] using hb'.trans_lt ht

theorem half_amp {U : ℝ → Trial G} (hU : ∀ t, 0 < t → Half Q o Y ℓ t (U t))
    {g : Trial G} (hu : ∀ f : Trial G, (∀ j : Trial G, cost v f ≤ cost v j) → f.amp = g.amp) :
    Tendsto (fun t => (U t).amp) atTop (𝓝 g.amp) := by
  rw [tendsto_iff_ultrafilter]
  intro l hl
  have ht := (half_cost Q o Y ℓ h hg hU).mono_left hl
  have hb := ht.eventually_le_const (lt_add_one _)
  obtain ⟨f,hf,_,he⟩ := trial_limit hg.compact (fun x hx => hg.nn x hx : G ⊆ quadrant ι)
    h.1 l U hb
  have hh := he _ _ ht (Eventually.of_forall fun _ => le_rfl)
  have he' := hu f (fun j => hh.trans (by simpa [bill] using lower_bill Q o Y ℓ 0 h hg j))
  rwa [← he']

end RenewableSelfRevision.Spectrum

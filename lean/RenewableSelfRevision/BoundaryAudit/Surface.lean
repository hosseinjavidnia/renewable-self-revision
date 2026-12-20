import RenewableSelfRevision.Boundary.Response

/-! Effective actions may arise from continuous internal settings. Only
the realized average envelope and the disagreement event need to be
measurable. The numerical upper bounds must hold over the whole menu
at the prefix, without conditioning on a favorable actuation. -/
noncomputable section
namespace RenewableSelfRevision.Boundary.Surface
open MeasureTheory
open scoped Classical
variable {Ω A : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {E : Set Ω} {u v : Ω → ℝ} {a b : Ω → Option A} {δ U V β : ℝ}

structure Uniform (C : Ceiling A) (U V : ℝ) : Prop where
  nn : 0 ≤ U
  ordered : U ≤ V
  equal : ∀ i, (C.plus i + C.minus i)/2 ≤ U
  full : ∀ i j, (C.plus i + C.minus j)/2 ≤ V

theorem point {C : Ceiling A} (h : Uniform C U V) (x y : Option A) :
    C.charge x y ≤ U + if disagree x y then V-U else 0 := by
  cases x <;> cases y <;> simp only [Ceiling.charge,read,disagree]
  · simpa using h.nn
  · next i => simp; linarith [h.equal i,C.left i]
  · next i => simp; linarith [h.equal i,C.right i]
  next i j =>
    by_cases e : i = j
    · subst j
      simpa using h.equal i
    rw [if_pos e]
    linarith [h.full i j]

def score (C : Ω → Ceiling A) (E : Set Ω) (a b : Ω → Option A) :=
  Eᶜ.indicator (fun w => (C w).charge (a w) (b w))

theorem response (C : Ω → Ceiling A)
    (hu : Integrable u μ) (hv : Integrable v μ)
    (hu' : ∀ᵐ w ∂μ, u w ≤ 1) (hv' : ∀ᵐ w ∂μ, v w ≤ 1)
    (he : MeasurableSet E) (hd : μ.real E ≤ δ)
    (hi : Integrable (score C E a b) μ) (hm : MeasurableSet (splitEvent a b))
    (hU : 0 ≤ U) (hV : U ≤ V)
    (hc : ∀ᵐ w ∂μ, w ∉ E → Uniform (C w) U V)
    (hp : ∀ᵐ w ∂μ, w ∉ E → u w ≤ read (C w).plus (a w) ∧ v w ≤ read (C w).minus (b w)) :
    service μ u v ≤ δ + ∫ w, score C E a b w ∂μ ∧
    δ + (∫ w, score C E a b w ∂μ) ≤ δ + U + (V-U)*μ.real (splitEvent a b) := by
  constructor
  · have hj : Integrable (E.indicator (fun _ => (1:ℝ))) μ := (integrable_const _).indicator he
    have h1 : (∫ w, E.indicator (fun _ => (1:ℝ)) w ∂μ) = μ.real E := by
      rw [integral_indicator he,setIntegral_const,smul_eq_mul,mul_one]
    refine le_trans ?_ (add_le_add_right hd _)
    rw [service,←integral_add hu hv,←integral_div,←h1,←integral_add hj hi]
    refine integral_mono_ae ((hu.add hv).div_const _) (hj.add hi) ?_
    filter_upwards [hu',hv',hp] with w h1 h2 h3
    by_cases hw : w ∈ E
    · simp [score,Set.indicator,hw]
      linarith
    simp [score,Set.indicator,hw,Ceiling.charge]
    linarith [(h3 hw).1,(h3 hw).2]
  let D := splitEvent a b
  have hj : Integrable (D.indicator (fun _ => V-U)) μ := (integrable_const _).indicator hm
  have hh : ∫ w, score C E a b w ∂μ ≤ ∫ w, U + D.indicator (fun _ => V-U) w ∂μ := by
    refine integral_mono_ae hi ((integrable_const _).add hj) ?_
    filter_upwards [hc] with w hw
    by_cases h : w ∈ E
    · simp only [score,Set.indicator_of_notMem (show w ∉ Eᶜ from fun h' => h' h)]
      exact add_nonneg hU (Set.indicator_nonneg (fun _ _ => sub_nonneg.mpr hV) w)
    rw [score,Set.indicator_of_mem (Set.mem_compl h)]
    simpa [D,splitEvent,Set.indicator] using point (hw h) (a w) (b w)
  rw [integral_add (integrable_const _) hj,integral_const,measureReal_univ_eq_one,one_smul,
    integral_indicator hm,setIntegral_const,smul_eq_mul,mul_comm (μ.real _)] at hh
  linarith

theorem descendants {D J R : Set Ω} {z : ℝ} (h : z ≤ δ + U + (V-U)*μ.real D)
    (hu : U ≤ V) (hr : μ.real R ≤ β) :
    (D ⊆ R → z ≤ U + (V-U)*β + δ) ∧
    (U < V → D ⊆ R ∪ J → max 0 ((z-U-δ)/(V-U)-β) ≤ μ.real J) := by
  constructor
  · intro hD
    linarith [mul_le_mul_of_nonneg_left ((measureReal_mono hD).trans hr) (sub_nonneg.mpr hu)]
  intro hV hD
  have hh : (z-U-δ)/(V-U) ≤ μ.real D := (div_le_iff₀ (sub_pos.mpr hV)).mpr (by linarith)
  have he := (hh.trans (measureReal_mono hD)).trans (measureReal_union_le R J)
  exact max_le measureReal_nonneg (by linarith)

end RenewableSelfRevision.Boundary.Surface

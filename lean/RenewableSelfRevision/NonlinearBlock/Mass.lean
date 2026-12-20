import RenewableSelfRevision.NonlinearBlock.Tube
import RenewableSelfRevision.Coefficient.Return

/-! The shortened prefix and the closing tube are integrated against
independent increments under the exact law. -/
noncomputable section
namespace RenewableSelfRevision.NonlinearBlock
open Markov Wiener Nonlinear Set Filter Topology MeasureTheory
open scoped NNReal Classical RealInnerProductSpace
variable {κ ι S A E V : Type*} [Fintype κ] [Fintype ι] [Fintype S] [Fintype A]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (Q : Law S A) (o : S) (Y : S → A → E) (X : E →L[ℝ] (κ → ℝ))
  {b : (κ → ℝ) → (κ → ℝ)} {K : ℝ≥0} {G : Set (κ → ℝ)}
  {T B γ d ε : ℝ} {w : List A} {x : κ → ℝ} {i : S}

variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  [CompleteSpace E] (L : (ι → ℝ) →L[ℝ] E)
  {a : ℝ} (hb : LipschitzWith K b) (hu : Nonlinear.Nonexpansive b)
  (hg : Joint.Geometry G γ) (ha : 0 < a) (ha' : a < 1)
  (hd : 0 < d) (hs : 4*d ≤ (1-a)*γ) (ht : 0 ≤ T)
  (hr : Function.Surjective (X.comp L))

def value (b : (κ → ℝ) → (κ → ℝ)) (G : Set (κ → ℝ)) (ht : 0 ≤ T) (d : ℝ)
    (g : E →L[ℝ] ℝ) :=
  ∫ w, (returning X b G ht d).indicator (terminalWeight ht g) w ∂window L T

omit [Fintype κ] [Fintype ι] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] [CompleteSpace E] in
theorem terminal_join (ht : 0 ≤ T) (g : E →L[ℝ] ℝ) (w v : C(ℝ≥0,E)) :
    terminalWeight (add_nonneg ht zero_le_one) g
      (restrictPath (T+1) (splice T.toNNReal (w,v))) =
      Real.exp (g (v 1)) * terminalWeight ht g (restrictPath T w) := by
  rw [terminalWeight,terminalWeight,← Real.exp_add]
  have hw (U : ℝ) (u : C(ℝ≥0,E)) (hU : 0 ≤ U) : restrictPath U u (lastTime hU) = u U.toNNReal := congrArg u (NNReal.eq (Real.coe_toNNReal _ hU).symm)
  rw [hw,hw]
  simp [splice,Real.toNNReal_add ht zero_le_one,add_comm]

include hb hu hg ha ha' hd hs hr in
theorem compare :
    ∃ c M : ℝ, 0 < c ∧ 0 < M ∧ ∀ T : ℝ, ∀ ht : 0 ≤ T, ∀ g : E →L[ℝ] ℝ,
      c * Real.exp (-(‖g‖ * M)) * mass L X b (Upper.dilate a G) g T ≤
      value X L b G (add_nonneg ht zero_le_one) d g := by
  obtain ⟨A,M,hA,hp,hM,hv⟩ := tube X L hb hd hr
  refine ⟨_,_,hp,hM,?_⟩
  intro T ht g
  let W := project X T ⁻¹' live b (Upper.dilate a G) T 0
  let J := returning X b G (add_nonneg ht zero_le_one) d
  let V := terminalWeight ht g
  let V' := terminalWeight (add_nonneg ht zero_le_one) g
  have hm : MeasurableSet W := ((live_closed hb
    (Upper.dilate_closed hg.compact.isClosed) T 0).preimage (project_continuous X T)).measurableSet
  have hf : Integrable (W.indicator V) (window L T) := (terminal_integrable L ht g).indicator hm
  have hh : Integrable (J.indicator V') (window L (T+1)) :=
    (terminal_integrable L _ g).indicator (op X _).measurableSet
  let a' := restrictPath (T+1) ∘ splice (E:=E) T.toNNReal
  have hmap : MeasurePreserving a' ((law L).prod (law L)) (window L (T+1)) :=
    (show MeasurePreserving (restrictPath (T+1)) (law L) (window L (T+1))
      from ⟨restrictPath_measurable _,rfl⟩).comp (splice_law L T.toNNReal)
  rw [← hmap.map_eq] at hh
  have hfi := hf.comp_measurable (restrictPath_measurable T)
  have hgi := hh.comp_measurable hmap.measurable
  rw [mass_eq L X ht,← integral_indicator hm,value,← hmap.map_eq,
    integral_map hmap.measurable.aemeasurable hh.aestronglyMeasurable]
  have hw : (∫ w, W.indicator V w ∂window L T) =
      ∫ w, (W.indicator V ∘ restrictPath T) w ∂law L :=
    integral_map (restrictPath_measurable T).aemeasurable hf.aestronglyMeasurable
  rw [hw]
  refine Coefficient.prefix_suffix_lower hfi hgi
    (fun p => Set.indicator_nonneg (fun _ _ => Real.exp_nonneg _) _) hp.le (Real.exp_nonneg _) ?_
  intro w hw'
  have he : restrictPath T w ∈ W := by
    by_contra he
    simp only [Function.comp_apply,indicator_of_notMem he,lt_self_iff_false] at hw'
  refine ⟨A,hA,le_rfl,?_⟩
  intro v hv'
  have ha'' : a' (w,v) ∈ J := joined X hb hu hg ha ha' hd hs ht w v he (hv v hv').1
  simp only [Function.comp_apply,indicator_of_mem he,indicator_of_mem ha'']
  rw [show V' (a' (w,v)) = Real.exp (g (v 1))*V (restrictPath T w) from terminal_join ht g w v]
  have h1 := (g.le_opNorm (v 1)).trans
    (mul_le_mul_of_nonneg_left (hv v hv').2 (norm_nonneg _))
  rw [Real.norm_eq_abs] at h1
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (abs_le.mp h1).1) (Real.exp_nonneg _)

end RenewableSelfRevision.NonlinearBlock

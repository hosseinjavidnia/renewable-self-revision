import RenewableSelfRevision.Wiener.Refinement
import RenewableSelfRevision.Levy.Unique

noncomputable section
namespace RenewableSelfRevision.Wiener
open ProbabilityTheory MeasureTheory
open scoped NNReal MeasureTheory
variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]

def stopped (T : ℝ≥0) (w : C(ℝ≥0,E)) : C(ℝ≥0,E) :=
  ⟨fun t => w (min t T),by fun_prop⟩

def after (T : ℝ≥0) (w : C(ℝ≥0,E)) : C(ℝ≥0,E) :=
  ⟨fun t => w (T+t) - w T,by fun_prop⟩

/-- Concatenation when the second path starts at zero. -/
def splice (T : ℝ≥0) (p : C(ℝ≥0,E) × C(ℝ≥0,E)) : C(ℝ≥0,E) :=
  ⟨fun t => p.1 (min t T) + p.2 (t-T),by fun_prop⟩

theorem unsplice (T : ℝ≥0) (x y : C(ℝ≥0,E)) (h : y 0 = 0) :
    (stopped T (splice T (x,y)),after T (splice T (x,y))) = (stopped T x,y) := by
  apply Prod.ext
  · ext t
    simp [stopped,splice,tsub_eq_zero_of_le (min_le_right t T),h]
  · ext t
    simp [after,splice,h]

theorem splice_after (T : ℝ≥0) (w : C(ℝ≥0,E)) :
    splice T (stopped T w,after T w) = w := by
  ext t
  rcases le_total t T with ht | ht
  · simp [splice,stopped,after,min_eq_left ht,tsub_eq_zero_of_le ht]
  · simp [splice,stopped,after,min_eq_right ht,add_tsub_cancel_of_le ht]

variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

@[fun_prop] theorem stopped_measurable (T : ℝ≥0) : Measurable (stopped (E:=E) T) :=
  (ContinuousMap.measurable_iff_eval _).mpr fun _ => eval_measurable _

@[fun_prop] theorem after_measurable (T : ℝ≥0) : Measurable (after (E:=E) T) :=
  (ContinuousMap.measurable_iff_eval _).mpr fun _ => (eval_measurable _).sub (eval_measurable _)

@[fun_prop] theorem splice_measurable (T : ℝ≥0) : Measurable (splice (E:=E) T) :=
  (ContinuousMap.measurable_iff_eval _).mpr fun _ =>
    ((eval_measurable _).comp measurable_fst).add ((eval_measurable _).comp measurable_snd)

variable [NormedSpace ℝ E] (L : (ι → ℝ) →L[ℝ] E)

theorem identify {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → C(ℝ≥0,E)} (hm : Measurable X)
    (hz : ∀ᵐ ω ∂P, X ω 0 = 0)
    (hd : ∀ t : ℕ → ℝ≥0, Monotone t → ∀ n : ℕ,
      P.map (deltas t n ∘ X) = Measure.pi (fun k : Fin n => stepLaw L (dt t k.val))) :
    MeasurePreserving X P (law L) := by
  refine ⟨hm,Eq.symm (RenewableSelfRevision.Levy.ext_paths_finset
    (agree_finite (starts_zero L) ?_ ?_))⟩
  · exact (ae_map_iff hm.aemeasurable
      (measurableSet_eq_fun (eval_measurable _) measurable_const)).mpr hz
  · intro t ht n
    rw [Measure.map_map (deltas_measurable t n) hm,hd t ht,(joint_law L ht n).map_eq]

theorem after_law (T : ℝ≥0) : MeasurePreserving (after T) (law L) (law L) := by
  apply identify L (after_measurable T)
  · exact Filter.Eventually.of_forall fun w => by simp [after]
  intro t ht n
  let r (i : ℕ) := T+t i
  have hr : Monotone r := fun _ _ h => add_le_add_left (ht h) T
  have e : deltas t n ∘ (after T : C(ℝ≥0,E) → _) = deltas r n := by
    funext w i
    simp [deltas,after,r]
  rw [e,(joint_law L hr n).map_eq]
  simp [dt,r,add_tsub_add_eq_tsub_left]

theorem split_length {s t : ℝ≥0} (h : s ≤ t) (T : ℝ≥0) :
    (min t T - min s T) + ((t-T) - (s-T)) = t-s := by
  have h₁ : min s T ≤ min t T := min_le_min_right _ h
  have h₂ : s-T ≤ t-T := tsub_le_tsub_right h T
  have h₃ (x : ℝ≥0) : min x T + (x-T) = x := by
    rcases le_total x T with hx | hx
    · simp [min_eq_left hx, tsub_eq_zero_of_le hx]
    · rw [min_eq_right hx,add_tsub_cancel_of_le hx]
  apply NNReal.eq
  rw [NNReal.coe_add,NNReal.coe_sub h₁,NNReal.coe_sub h₂,NNReal.coe_sub h]
  have h₄ (x) := congrArg NNReal.toReal (h₃ x)
  simp only [NNReal.coe_add] at h₄
  linarith only [h₄ s,h₄ t]

variable [CompleteSpace E]

theorem product_steps_add {κ : Type*} [Fintype κ] (a b : κ → ℝ≥0) :
    (Measure.pi fun k => stepLaw L (a k)) ∗ (Measure.pi fun k => stepLaw L (b k)) =
      Measure.pi (fun k => stepLaw L (a k+b k)) := by
  classical
  apply Measure.ext_of_charFunDual
  funext g
  rw [charFunDual_conv,charFunDual_pi,charFunDual_pi,charFunDual_pi,← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun _ _ => ?_
  rw [step_char,step_char,step_char,← Complex.exp_add]
  push_cast
  congr 1
  ring

theorem splice_law (T : ℝ≥0) :
    MeasurePreserving (splice T) ((law L).prod (law L)) (law L) := by
  apply identify L (splice_measurable T)
  · have x : ∀ᵐ p ∂(law L).prod (law L), p.1 0 = 0 :=
      measurePreserving_fst.quasiMeasurePreserving.ae (starts_zero L)
    have y : ∀ᵐ p ∂(law L).prod (law L), p.2 0 = 0 :=
      measurePreserving_snd.quasiMeasurePreserving.ae (starts_zero L)
    filter_upwards [x,y] with p hx hy
    simp [splice,hx,hy]
  intro t ht n
  let u (k : ℕ) := min (t k) T
  let v (k : ℕ) := t k - T
  have hu : Monotone u := fun _ _ h => min_le_min_right _ (ht h)
  have hv : Monotone v := fun _ _ h => tsub_le_tsub_right (ht h) T
  have e : ((law L).prod (law L)).map (deltas t n ∘ splice T) =
      (law L).map (deltas u n) ∗ (law L).map (deltas v n) := by
    rw [Measure.conv,Measure.map_prod_map _ _ (deltas_measurable ..) (deltas_measurable ..),
      Measure.map_map (by fun_prop) ((deltas_measurable ..).prodMap (deltas_measurable ..))]
    apply congrArg (fun f => ((law L).prod (law L)).map f)
    funext p k
    simp [deltas,splice,u,v]
    abel
  rw [e,(joint_law L hu n).map_eq,(joint_law L hv n).map_eq,product_steps_add]
  exact congrArg Measure.pi (funext fun k =>
    congrArg (stepLaw L) (split_length (ht (Nat.le_succ k.val)) T))

theorem split_law (T : ℝ≥0) :
    (law L).map (fun w => (stopped T w,after T w)) =
      ((law L).map (stopped T)).prod (law L) := by
  have m := (stopped_measurable (E:=E) T).prodMk (after_measurable T)
  calc
    _ = ((law L).prod (law L)).map ((fun w => (stopped T w,after T w)) ∘ splice T) := by
      rw [← Measure.map_map m (splice_measurable T),(splice_law L T).map_eq]
    _ = ((law L).prod (law L)).map (Prod.map (stopped T) id) := by
      apply Measure.map_congr
      filter_upwards [measurePreserving_snd.quasiMeasurePreserving.ae (starts_zero L)]
        with p hp
      exact unsplice T p.1 p.2 hp
    _ = _ := by rw [← Measure.map_prod_map _ _ (stopped_measurable _) measurable_id,Measure.map_id]

theorem split_independent (T : ℝ≥0) : IndepFun (stopped T) (after T) (law L) := by
  apply (indepFun_iff_map_prod_eq_prod_map_map (stopped_measurable T).aemeasurable
      (after_measurable T).aemeasurable).mpr
  rw [(after_law L T).map_eq]
  exact split_law L T

end RenewableSelfRevision.Wiener

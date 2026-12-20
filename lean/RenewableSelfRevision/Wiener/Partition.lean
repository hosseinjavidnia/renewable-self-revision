import RenewableSelfRevision.Wiener.Gaussian
import Mathlib.Probability.Independence.Integration

noncomputable section
namespace RenewableSelfRevision.Wiener
open ProbabilityTheory MeasureTheory
open scoped NNReal

/-! Reindex the product of independent time trajectories as a product of
independent driver vectors, with arbitrary coordinate laws. -/
theorem transpose_law {ι κ : Type*} [Fintype ι] [Fintype κ]
    (μ : ι → κ → Measure ℝ) [∀ i j, IsProbabilityMeasure (μ i j)] :
    MeasurePreserving (fun (x : ι → κ → ℝ) (k : κ) (i : ι) => x i k)
      (Measure.pi (fun i => Measure.pi (μ i)))
      (Measure.pi (fun k => Measure.pi (fun i => μ i k))) := by
  let row : (ι → κ → ℝ) → (ι × κ → ℝ) := fun x p => x p.1 p.2
  let col : (κ → ι → ℝ) → (ι × κ → ℝ) := fun x p => x p.2 p.1
  let unpack : (ι × κ → ℝ) → (κ → ι → ℝ) := fun x k i => x (i,k)
  have mr : Measurable row := by unfold row; fun_prop
  have mc : Measurable col := by unfold col; fun_prop
  have mu : Measurable unpack := by unfold unpack; fun_prop
  let P := Measure.pi (fun i => Measure.pi (μ i))
  let Q := Measure.pi (fun k => Measure.pi (fun i => μ i k))
  let R := Measure.pi (fun p : ι × κ => μ p.1 p.2)
  have er : R = P.map row := by
    refine Measure.pi_eq fun s hs => ?_
    have e : row ⁻¹' (Set.univ.pi s) =
        Set.univ.pi fun i => Set.univ.pi fun k => s (i,k) := by
      ext x
      simp [row]
    rw [Measure.map_apply mr (.univ_pi hs),e]
    simp [P,Measure.pi_pi,Fintype.prod_prod_type]
  have ec : R = Q.map col := by
    refine Measure.pi_eq fun s hs => ?_
    have e : col ⁻¹' (Set.univ.pi s) =
        Set.univ.pi fun k => Set.univ.pi fun i => s (i,k) := by
      ext x
      simp [col]
      exact forall_comm
    rw [Measure.map_apply mc (.univ_pi hs),e]
    simp only [Q,Measure.pi_pi,Fintype.prod_prod_type]
    rw [Finset.prod_comm]
  refine ⟨mu.comp mr,?_⟩
  change P.map (unpack ∘ row) = Q
  rw [← Measure.map_map mu mr, ← er, ec, Measure.map_map mu mc]
  exact Measure.map_id

def dt (t : ℕ → ℝ≥0) (k : ℕ) := t (k+1) - t k

def scalarVector (t : ℕ → ℝ≥0) (n : ℕ) (ω : ℝ≥0 → ℝ) (k : Fin n) :=
  brownian (t (k.val+1)) ω - brownian (t k.val) ω

theorem scalar_steps {t : ℕ → ℝ≥0} (ht : Monotone t) (n : ℕ) :
    MeasurePreserving (scalarVector t n) gaussianLimit
      (Measure.pi (fun k : Fin n => gaussianReal 0 (dt t k.val))) := by
  have hm (i : Fin n) : Measurable (fun ω => scalarVector t n ω i) :=
    (measurable_brownian _).sub (measurable_brownian _)
  have ht' : Monotone (fun k : Fin (n+2) => t k.val) :=
    fun _ _ h => ht h
  have h := (hasIndepIncrements_brownian n _ ht').precomp
    (Fin.castSucc_injective n)
  refine ⟨measurable_pi_iff.mpr hm,?_⟩
  have h₀ : iIndepFun (fun k : Fin n => fun ω => scalarVector t n ω k) gaussianLimit := h
  have h₁ := (iIndepFun_iff_map_fun_eq_pi_map (fun k => (hm k).aemeasurable)).mp h₀
  refine h₁.trans (congrArg Measure.pi (funext fun k => ?_))
  exact (scalar_law (ht (Nat.le_succ k.val))).map_eq

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (L : (ι → ℝ) →L[ℝ] E)

def deltas (t : ℕ → ℝ≥0) (n : ℕ) (w : C(ℝ≥0,E)) (k : Fin n) :=
  w (t (k.val+1)) - w (t k.val)

theorem process_steps {t : ℕ → ℝ≥0} (ht : Monotone t) (n : ℕ) :
    MeasurePreserving
      (fun (ω : Sample ι) (k : Fin n) => process L (t (k.val+1)) ω - process L (t k.val) ω)
      (base ι) (Measure.pi (fun k : Fin n => stepLaw L (dt t k.val))) := by
  have row := measurePreserving_pi (fun _ : ι => gaussianLimit)
    (fun _ => Measure.pi (fun k : Fin n => gaussianReal 0 (dt t k.val)))
    (f:=fun _ => scalarVector t n) (fun _ => scalar_steps ht n)
  have col := transpose_law (fun (_ : ι) (k : Fin n) => gaussianReal 0 (dt t k.val))
  have proj := measurePreserving_pi
    (fun k : Fin n => Measure.pi (fun _ : ι => gaussianReal 0 (dt t k.val)))
    (fun k => stepLaw L (dt t k.val)) (f:=fun _ => L)
    (fun _ => ⟨L.continuous.measurable,rfl⟩)
  simp_rw [process_increment]
  exact proj.comp (col.comp row)

variable [SecondCountableTopology E]

omit [NormedSpace ℝ E] in
@[fun_prop] theorem deltas_measurable (t : ℕ → ℝ≥0) (n : ℕ) : Measurable (deltas (E:=E) t n) :=
  measurable_pi_iff.mpr fun _ => (eval_measurable _).sub (eval_measurable _)

theorem joint_law {t : ℕ → ℝ≥0} (ht : Monotone t) (n : ℕ) :
    HasLaw (deltas t n) (Measure.pi (fun k : Fin n => stepLaw L (dt t k.val))) (law L) := by
  refine ⟨(deltas_measurable t n).aemeasurable,?_⟩
  rw [law,Measure.map_map (deltas_measurable _ _) (path_measurable L)]
  exact (process_steps L ht n).map_eq

theorem independent {t : ℕ → ℝ≥0} (ht : Monotone t) (n : ℕ) :
    iIndepFun (fun k : Fin n => fun w : C(ℝ≥0,E) => deltas t n w k) (law L) := by
  have h (k : Fin n) : HasLaw (fun w : C(ℝ≥0,E) => deltas t n w k)
      (stepLaw L (dt t k.val)) (law L) := eval_law L (ht (Nat.le_succ k.val))
  apply (iIndepFun_iff_map_fun_eq_pi_map (fun k => (h k).aemeasurable)).mpr
  exact (joint_law L ht n).map_eq.trans (congrArg Measure.pi (funext fun k => (h k).map_eq.symm))

end RenewableSelfRevision.Wiener

import RenewableSelfRevision.Wiener.Partition

/-! Exact transforms for a monotone time prefix. Zero-length segments and
degenerate projection variances are allowed. -/
noncomputable section
namespace RenewableSelfRevision.Wiener
open ProbabilityTheory MeasureTheory Finset
open scoped NNReal
variable {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (L : (ι → ℝ) →L[ℝ] E)

def testSum (t : ℕ → ℝ≥0) (n : ℕ) (g : ℕ → E →L[ℝ] ℝ) (w : C(ℝ≥0,E)) :=
  ∑ k ∈ range n, g k (w (t (k+1)) - w (t k))

def testVar (t : ℕ → ℝ≥0) (n : ℕ) (g : ℕ → E →L[ℝ] ℝ) :=
  ∑ k ∈ range n, dt t k * energy L (g k)

theorem weighted_partition {t : ℕ → ℝ≥0} (ht : Monotone t) (n : ℕ)
    (g : ℕ → E →L[ℝ] ℝ) :
    HasLaw (testSum t n g) (gaussianReal 0 (testVar L t n g)) (law L) := by
  let f (k : Fin n) (w : C(ℝ≥0,E)) := g k.val (deltas t n w k)
  have fLaw (k : Fin n) : HasLaw (f k)
      (gaussianReal 0 (dt t k.val * energy L (g k.val))) (law L) :=
    increment_projection L (g k.val) (ht (Nat.le_succ k.val))
  have mf (k : Fin n) : Measurable (f k) :=
    (g k.val).continuous.measurable.comp
      ((eval_measurable _).sub (eval_measurable _))
  have e : testSum t n g = fun w => ∑ k : Fin n, f k w := by
    funext w
    exact (Fin.sum_univ_eq_sum_range
      (fun i => g i (w (t (i+1)) - w (t i))) n).symm
  have ms : Measurable (testSum t n g) := e.symm ▸ (Finset.measurable_sum _ (fun k _ => mf k))
  refine ⟨ms.aemeasurable, Measure.ext_of_charFun ?_⟩
  funext u
  let h (z : ℝ) := Complex.exp (u * (z:ℂ) * Complex.I)
  have mh : Measurable h := by unfold h; fun_prop
  have ind : iIndepFun (fun k : Fin n => fun w => h (f k w)) (law L) :=
    (independent L ht n).comp (fun k => h ∘ (g k.val))
      (fun k => mh.comp (g k.val).continuous.measurable)
  have hi (k : Fin n) : (∫ w, h (f k w) ∂law L) =
      Complex.exp (-((dt t k.val * energy L (g k.val) : ℝ≥0) : ℂ) * u^2 / 2) := by
    rw [← integral_map (mf k).aemeasurable mh.aestronglyMeasurable,(fLaw k).map_eq]
    unfold h
    rw [← charFun_apply_real]
    rw [charFun_gaussianReal]
    push_cast
    congr 1
    ring
  rw [charFun_apply_real,integral_map ms.aemeasurable mh.aestronglyMeasurable,e]
  simp only [h,Complex.ofReal_sum,mul_sum,sum_mul,Complex.exp_sum]
  change (∫ w, ∏ k : Fin n, h (f k w) ∂law L) = _
  rw [ind.integral_fun_prod_eq_prod_integral (fun k => (mh.comp (mf k)).aestronglyMeasurable)]
  simp_rw [hi]
  rw [← Complex.exp_sum, charFun_gaussianReal,testVar,
    ← Fin.sum_univ_eq_sum_range]
  push_cast
  simp only [mul_zero,zero_mul,zero_sub,sum_mul,sum_div,← sum_neg_distrib]
  congr 1
  exact sum_congr rfl fun _ _ => by ring

theorem partition_mgf {t : ℕ → ℝ≥0} (ht : Monotone t) (n : ℕ)
    (g : ℕ → E →L[ℝ] ℝ) (u : ℝ) :
    mgf (testSum t n g) (law L) u = Real.exp ((testVar L t n g:ℝ) * u^2 / 2) := by
  rw [mgf_gaussianReal (weighted_partition L ht n g).map_eq]
  simp

theorem partition_char {t : ℕ → ℝ≥0} (ht : Monotone t) (n : ℕ)
    (g : ℕ → E →L[ℝ] ℝ) (u : ℝ) :
    (∫ w, Complex.exp (u * (testSum t n g w:ℂ) * Complex.I) ∂law L) =
      Complex.exp (-((testVar L t n g:ℝ):ℂ) * (u:ℂ)^2 / 2) := by
  let h (z : ℝ) := Complex.exp (u * (z:ℂ) * Complex.I)
  have mh : Measurable h := by unfold h; fun_prop
  have fac := weighted_partition L ht n g
  rw [← integral_map fac.aemeasurable mh.aestronglyMeasurable,fac.map_eq]
  unfold h
  rw [← charFun_apply_real, charFun_gaussianReal]
  push_cast
  congr 1
  ring

end RenewableSelfRevision.Wiener

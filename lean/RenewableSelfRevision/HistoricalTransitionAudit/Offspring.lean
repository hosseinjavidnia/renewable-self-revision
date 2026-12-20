import RenewableSelfRevision.HistoricalTransitionAudit.Tree
import Mathlib.Probability.Independence.Integration

noncomputable section
namespace RenewableSelfRevision.HistoricalTransitionAudit.Tree
open Real MeasureTheory ProbabilityTheory Finset HistoricalDynamics.Descendants Predictor

variable {Ω Θ S : Type*} [MeasurableSpace Ω] [MeasurableSpace Θ]
  {ν : Measure Θ} [IsProbabilityMeasure ν]

theorem oneParent (Y : Θ → ℕ) (hY : Measurable Y) (a s : ℝ)
    (hs : 0≤s ∧ s≤1) (h : ∀ n,(ν.map Y).real {n}=poisson a n) :
    (∫ t, (1-s)^Y t ∂ν) = exp (a*(-s)) := by
  let f (n : ℕ) := (1-s)^n
  have hm : Measurable f := measurable_of_countable f
  have hc : Integrable f (ν.map Y) := by
    refine (integrable_const (1:ℝ)).mono' hm.aestronglyMeasurable (ae_of_all _ fun n => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (sub_nonneg.mpr hs.2) _)]
    exact pow_le_one₀ (sub_nonneg.mpr hs.2) (sub_le_self _ hs.1)
  change ∫ t, f (Y t) ∂ν = _
  rw [←integral_map hY.aemeasurable hm.aestronglyMeasurable,integral_countable' hc]
  simp_rw [h,smul_eq_mul]
  simpa only [f,sub_sub_cancel_left] using (poissonPGF a (1-s)).tsum_eq

variable [Fintype S]

abbrev Draws (a : S → ℕ) := ((Σ i,Fin (a i)) × S) → Θ → ℕ

def cohort {a : S → ℕ} (Y : Draws (Θ:=Θ) a) (t : Θ) (j : S) :=
  ∑ r : (Σ i,Fin (a i)),Y (r,j) t

theorem progeny (K : Matrix S S ℝ) (s : S → ℝ) (hs : ∀ j,0≤s j ∧ s j≤1)
    {a : S → ℕ} (Y : Draws (Θ:=Θ) a) (hm : ∀ k,Measurable (Y k))
    (hind : iIndepFun Y ν)
    (h : ∀ k n, (ν.map (Y k)).real {n}=poisson (K k.1.1 k.2) n) :
    (∫ t, test s (cohort Y t) ∂ν) = test (step K s) a := by
  let f := fun (k : (Σ i,Fin (a i)) × S) (n : ℕ) => (1-s k.2)^n
  have he (t : Θ) : test s (cohort Y t) = ∏ k, f k (Y k t) := by
    simp only [test,cohort,f,←prod_pow_eq_pow_sum,Fintype.prod_prod_type]
    exact Finset.prod_comm
  simp_rw [he]
  rw [hind.integral_fun_prod_comp (f:=f) (fun k => (hm k).aemeasurable)
    (fun k => (measurable_of_countable _).aestronglyMeasurable)]
  have hw (k : (Σ i,Fin (a i)) × S) :
      (∫ t, f k (Y k t) ∂ν) = exp (K k.1.1 k.2 * (-s k.2)) :=
    oneParent _ (hm k) _ _ (hs _) (h k)
  simp_rw [hw,Fintype.prod_prod_type,Fintype.prod_sigma]
  simp [test,step,Matrix.mulVec,dotProduct,←Real.exp_sum,←Finset.sum_neg_distrib]

variable {μ : Measure Ω}

theorem iterate (N : ℕ → Ω → S → ℕ) (K : Matrix S S ℝ)
    (Y : ∀ _n : ℕ, ∀ a : S → ℕ, Draws (Θ:=Θ) a)
    (hm : ∀ n a k,Measurable (Y n a k))
    (hind : ∀ n a,iIndepFun (Y n a) ν)
    (h : ∀ n a k r,(ν.map (Y n a k)).real {r}=poisson (K k.1.1 k.2) r)
    (law : ∀ n s, (∀ j,0≤s j ∧ s j≤1) →
      pgf μ N (n+1) s = ∫ ω, ∫ t, test s (cohort (Y n (N n ω)) t) ∂ν ∂μ) :
    OneStep μ N K := by
  intro n s hs
  rw [law _ _ hs]
  exact integral_congr_ae (ae_of_all _ fun ω =>
    progeny K s hs (Y n _) (hm n (N n ω)) (hind n _) (h n _))

end RenewableSelfRevision.HistoricalTransitionAudit.Tree

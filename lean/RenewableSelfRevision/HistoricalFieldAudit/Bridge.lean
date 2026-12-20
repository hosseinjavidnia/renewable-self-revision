import RenewableSelfRevision.Wiener.Basic
import RenewableSelfRevision.Levy.Unique

/-! Endpoint-independent residuals on the full path space. -/
noncomputable section
namespace RenewableSelfRevision.HistoricalFieldAudit
open ProbabilityTheory MeasureTheory
open scoped NNReal

abbrev Ω := ℝ≥0 → ℝ
abbrev Path := C(ℝ≥0,ℝ)

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

theorem projectedIndependence {X : Ω → E} {Y : Ω → ℝ} (hX : Measurable X)
    (hY : Measurable Y) (h : ∀ L : E →L[ℝ] ℝ, IndepFun (L ∘ X) Y gaussianLimit) :
    IndepFun X Y gaussianLimit := by
  refine (indepFun_iff_charFunDual_prod hX.aemeasurable hY.aemeasurable).2 fun L => ?_
  let l := L.comp (ContinuousLinearMap.inl ℝ E ℝ)
  let r := L.comp (ContinuousLinearMap.inr ℝ E ℝ)
  let a (x : ℝ) := Complex.exp (x * Complex.I)
  let b (y : ℝ) := a (r y)
  have ha : Measurable a := by unfold a; fun_prop
  have hb : Measurable b := ha.comp r.continuous.measurable
  have hi := ((h l).comp ha hb).integral_mul_eq_mul_integral
    (ha.comp (l.continuous.measurable.comp hX)).aestronglyMeasurable
    (hb.comp hY).aestronglyMeasurable
  simp only [charFunDual_apply]
  rw [integral_map (hX.prodMk hY).aemeasurable (by fun_prop),
    integral_map hX.aemeasurable (by fun_prop), integral_map hY.aemeasurable (by fun_prop)]
  refine Eq.trans ?_ hi
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun ω => by
    change Complex.exp (↑(L (X ω,Y ω)) * Complex.I) = a (l (X ω)) * a (r (Y ω))
    rw [← L.comp_inl_add_comp_inr, Complex.ofReal_add, add_mul, Complex.exp_add]
end

def res (u V : ℝ≥0) : Ω → ℝ := brownian u - ((u : ℝ) / V) • brownian V

@[fun_prop] theorem res_measurable (u V : ℝ≥0) : Measurable (res u V) :=
  (measurable_brownian u).sub (measurable_const.mul (measurable_brownian V))

theorem res_two (u V : ℝ≥0) : MemLp (res u V) 2 gaussianLimit :=
  HasGaussianLaw.memLp_two.sub (HasGaussianLaw.memLp_two.const_mul _)

theorem res_zero {u V : ℝ≥0} (h : u ≤ V) :
    cov[res u V,brownian V;gaussianLimit] = 0 := by
  by_cases hv : V = 0
  · have hu : u = 0 := le_bot_iff.mp (show u ≤ (⊥ : ℝ≥0) by simpa [hv] using h)
    simp [res,hu,hv,covariance_brownian]
  rw [res,covariance_sub_left (Y:=((u : ℝ) / V) • brownian V) HasGaussianLaw.memLp_two
    (HasGaussianLaw.memLp_two (X:=brownian V) (P:=gaussianLimit) |>.const_mul _)
    HasGaussianLaw.memLp_two,covariance_smul_left,covariance_brownian,covariance_brownian,
    min_eq_left h,min_self,div_mul_cancel₀ _ (by exact_mod_cast hv), sub_self]

variable {ι : Type*} [Fintype ι]

theorem res_scalar {V : ℝ≥0} {u : ι → ℝ≥0} (h : ∀ i, u i ≤ V)
    (L : (ι → ℝ) →L[ℝ] ℝ) :
    IndepFun (L ∘ fun ω i => res (u i) V ω) (brownian V) gaussianLimit := by
  classical
  let f (ω : Ω) (i : ι) := res (u i) V ω
  let g (b : Bool) : Ω → ℝ := if b then brownian V else L ∘ f
  let S := insert V (Finset.univ.image u)
  let e : S := ⟨V,by simp [S]⟩
  let s (i : ι) : S := ⟨u i,by simp [S]⟩
  let M : (S → ℝ) →L[ℝ] (ι → ℝ) :=
    { toFun := fun x i => x (s i) - ((u i : ℝ) / V) * x e
      map_add' := by intros; ext; simp; ring
      map_smul' := by intros; ext; simp; ring
      cont := by fun_prop }
  let A : Bool → ((S → ℝ) →L[ℝ] ℝ) :=
    fun b => if b then ContinuousLinearMap.proj e else L.comp M
  have hg : HasGaussianLaw (fun ω i => g i ω) gaussianLimit := by
    have eq : (fun ω i => g i ω) =
        ContinuousLinearMap.pi A ∘ fun ω => S.restrict (brownian · ω) := by
      funext ω b
      cases b <;> rfl
    rw [eq]
    infer_instance
  have hc : cov[L ∘ f,brownian V;gaussianLimit] = 0 := by
    let a (i : ι) := L (Pi.single i (1 : ℝ))
    have ef : L ∘ f = ∑ i, a i • res (u i) V := by
      funext ω
      rw [Function.comp_apply,← Finset.univ_sum_single (f ω),map_sum,Finset.sum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      have e1 : (Pi.single i (f ω i) : ι → ℝ) = (f ω i) • (Pi.single i (1 : ℝ) : ι → ℝ) := by
        ext j
        by_cases hij : j = i
        · subst j; simp
        · simp [hij]
      rw [e1,map_smul,Pi.smul_apply,smul_eq_mul,smul_eq_mul,mul_comm]
    rw [ef,covariance_sum_left (X:=fun i => a i • res (u i) V) (fun i => (res_two _ _).const_mul _) HasGaussianLaw.memLp_two]
    exact Finset.sum_eq_zero fun i _ => by rw [covariance_smul_left,res_zero (h i),mul_zero]
  have hi : iIndepFun g gaussianLimit := by
    apply HasGaussianLaw.iIndepFun_of_covariance_eq_zero (h1 := hg)
    intro i j hij
    cases i <;> cases j
    · contradiction
    · exact hc
    · rw [covariance_comm]
      exact hc
    · contradiction
  exact hi.indepFun (show false ≠ true by decide)

theorem res_independent {V : ℝ≥0} {u : ι → ℝ≥0} (h : ∀ i, u i ≤ V) :
    IndepFun (fun ω i => res (u i) V ω) (brownian V) gaussianLimit :=
  projectedIndependence (measurable_pi_iff.mpr fun _ => res_measurable ..)
    (measurable_brownian _) (res_scalar h)

def residual (V : ℝ≥0) (ω : Ω) : Path :=
  ⟨fun u => res (min u V) V ω, by
    change Continuous (fun u : ℝ≥0 => brownian (min u V) ω - (↑(min u V) / (V : ℝ)) * brownian V ω)
    exact ((continuous_brownian ω).comp (continuous_id.min continuous_const)).sub
      (by fun_prop)⟩

@[fun_prop] theorem residual_measurable (V : ℝ≥0) : Measurable (residual V) :=
  (ContinuousMap.measurable_iff_eval _).mpr fun _ => res_measurable ..

theorem residual_independent (V : ℝ≥0) :
    IndepFun (residual V) (brownian V) gaussianLimit := by
  refine indepFun_iff_measure_inter_preimage_eq_mul.mpr fun s t hs ht => ?_
  let B := brownian V ⁻¹' t
  have E : (gaussianLimit.restrict B).map (residual V) =
      (gaussianLimit B) • gaussianLimit.map (residual V) := by
    apply RenewableSelfRevision.Levy.ext_paths_finset
    intro I
    let x (w : Path) (i : I) := w i.val
    have hx : Measurable x := measurable_pi_iff.mpr fun i => RenewableSelfRevision.Wiener.eval_measurable _
    have hi : IndepFun (x ∘ residual V) (brownian V) gaussianLimit :=
      res_independent (u:=fun i : I => min i.val V) fun i => min_le_right .. 
    ext U hU
    rw [Measure.map_apply hx hU,Measure.map_apply hx hU,
      Measure.smul_apply,smul_eq_mul,Measure.map_apply (residual_measurable V) (hx hU),
      Measure.map_apply (residual_measurable V) (hx hU),
      Measure.restrict_apply (residual_measurable V (hx hU)),mul_comm]
    exact hi.measure_inter_preimage_eq_mul U t hU ht
  have e := congrArg (fun m : Measure Path => m s) E
  dsimp only at e
  rw [Measure.smul_apply,smul_eq_mul,Measure.map_apply (residual_measurable V) hs,
    Measure.map_apply (residual_measurable V) hs,
    Measure.restrict_apply (residual_measurable V hs),mul_comm] at e
  exact e

end RenewableSelfRevision.HistoricalFieldAudit

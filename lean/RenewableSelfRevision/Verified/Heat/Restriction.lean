import RenewableSelfRevision.Verified.Heat.Domain
noncomputable section
namespace RenewableSelfRevision.Neumann.Restriction
open HistoricalFieldClosure MeasureTheory Filter Set Topology Real

variable {K : Type*} [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K]
  [BorelSpace K] {μ : Measure K} [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
  {F E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {D : ℝ} (A : Restriction μ F E D)

theorem identity (f : Profile K) : A.R 0 f = f := by
  apply embedding (μ:=μ)
  rw [A.restrict 0 le_rfl,A.S_zero]

theorem compose (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) (f : Profile K) :
    A.R s (A.R t f) = A.R (s+t) f := by
  apply embedding (μ:=μ)
  rw [A.restrict s hs,A.restrict t ht,A.S_comp s t hs ht,
    A.restrict (s+t) (add_nonneg hs ht)]

theorem conservative (t : ℝ) (ht : 0 ≤ t) : A.R t 1 = 1 := by
  apply embedding (μ:=μ)
  rw [A.restrict t ht,← A.val_one,A.orbit A.weak_unit ht]
  simp

def heat : Heat K where
  T t := A.R (max t 0)
  zero f := by simpa using A.identity f
  comp s t hs ht f := by
    rw [max_eq_left hs,max_eq_left ht,max_eq_left (add_nonneg hs ht),A.compose s t hs ht]
  pos t _ := A.positive _ (le_max_right t 0)
  one t _ := A.conservative _ (le_max_right t 0)
  strong f := (A.R_cont f).comp_continuous (continuous_id.max continuous_const)
    (fun t => le_max_right t 0)

theorem eigenfunction {u : F} {lam : ℝ} (he : A.Weak u lam) :
    ∃! f : Profile K, embed μ f = A.val u ∧ A.heat.Generator f ((-(D*lam)) • f) := by
  obtain ⟨w,hw⟩ := A.smooth (A.val u)
  let f := exp (D*lam) • w
  have hf : embed μ f = A.val u := by
    unfold f
    rw [map_smul,hw,A.orbit he zero_le_one,smul_smul,← exp_add]
    simp
  refine ⟨f,⟨hf,?_⟩,fun g hg => embedding (μ:=μ) (hg.1.trans hf.symm)⟩
  have ho (t : ℝ) (ht : 0 ≤ t) : A.heat.T t f = exp (-(D*lam)*t) • f := by
    apply embedding (μ:=μ)
    change embed μ (A.R (max t 0) f) = _
    rw [max_eq_left ht,A.restrict t ht,hf,A.orbit he ht,map_smul,hf]
  have hD := (((hasDerivAt_id' (0:ℝ)).const_mul (-(D*lam))).exp.smul_const f)
  rw [mul_zero,exp_zero,one_mul,mul_one] at hD
  exact hD.hasDerivWithinAt.congr ho (ho 0 le_rfl)

theorem source {β : ℝ} (hb : 0 < β) (g : Profile K) :
    IntegrableOn (fun s => A.heat.damp β s g) (Ioi 0) ∧
    ∀ f : Profile K, A.heat.Generator f (β • f - g) ↔
      f = ∫ s in Ioi (0 : ℝ), A.heat.damp β s g :=
  ⟨A.heat.forced_integrable hb g,A.heat.forced_resolvent hb g⟩

end RenewableSelfRevision.Neumann.Restriction


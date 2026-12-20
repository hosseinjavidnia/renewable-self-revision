import RenewableSelfRevision.HistoricalGradientAudit.Rows

noncomputable section
namespace RenewableSelfRevision.HistoricalGradientAudit
open Module Real Finset
open scoped RealInnerProductSpace
variable {I D : Type*} [Fintype I] [Fintype D]
    {J : V D →L[ℝ] V I} {x : V D} {F : V D → V I}

def outputs (F : V D → V I) (x : V D) : Set (Dual ℝ (V D)) :=
  {g | ∃ l : V I → ℝ, DifferentiableAt ℝ l (F x) ∧
    HasFDerivAt (l ∘ F) g.toContinuousLinearMap x}

def entryRow (J : V D →L[ℝ] V I) (i : I) := ((EuclideanSpace.proj i).comp J).toLinearMap

theorem scalarSet (h : HasFDerivAt F J x) :
    outputs F x = (LinearMap.range J.toLinearMap.dualMap : Set (Dual ℝ (V D))) := by
  ext g
  constructor
  · intro hg
    obtain ⟨y,hy⟩ := (HistoricalFormation.scalar h g.toContinuousLinearMap).mp hg
    refine ⟨y.toLinearMap,?_⟩
    exact (congrArg (fun z : V D →L[ℝ] ℝ => z.toLinearMap) hy).symm
  rintro ⟨y,rfl⟩
  apply (HistoricalFormation.scalar h _).mpr
  exact ⟨y.toContinuousLinearMap,rfl⟩

theorem transposeAction {l : V I → ℝ} {a : V I} {u : V I →L[ℝ] ℝ}
    (h : HasFDerivAt F J x) (hl : HasFDerivAt l u (F x))
    (ha : ∀ z, u z = ⟪a,z⟫) :
    HasFDerivAt (l ∘ F) (u.comp J) x ∧
    (∀ v, (u.comp J) v = ⟪J.toLinearMap.adjoint a,v⟫) := by
  refine ⟨hl.comp x h,fun v => ?_⟩
  rw [ContinuousLinearMap.comp_apply,ha,LinearMap.adjoint_inner_left]
  rfl

theorem combination [DecidableEq I] (J : V D →L[ℝ] V I) (y : Dual ℝ (V I)) :
    J.toLinearMap.dualMap y =
      ∑ i, y (EuclideanSpace.single i 1) • entryRow J i := by
  apply LinearMap.ext
  intro v
  change y (J v) = _
  conv_lhs => rw [decompose (J v)]
  rw [map_sum,LinearMap.sum_apply]
  apply sum_congr rfl
  intro i _
  rw [map_smul,LinearMap.smul_apply,smul_eq_mul,smul_eq_mul,mul_comm]
  rfl

theorem rowSpan [DecidableEq I] (J : V D →L[ℝ] V I) :
    Submodule.span ℝ (Set.range (entryRow J)) = LinearMap.range J.toLinearMap.dualMap := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact ⟨(EuclideanSpace.proj i).toLinearMap,rfl⟩
  rintro _ ⟨y,rfl⟩
  rw [combination J y]
  exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _
    (Submodule.subset_span (Set.mem_range_self i)))

theorem dimension (h : HasFDerivAt F J x) :
    finrank ℝ (Submodule.span ℝ (outputs F x)) = finrank ℝ (LinearMap.range J.toLinearMap) ∧
    finrank ℝ (LinearMap.range J.toLinearMap) ≤ min (Fintype.card I) (Fintype.card D) := by
  rw [scalarSet h, Submodule.span_eq, LinearMap.finrank_range_dualMap_eq_finrank_range]
  refine ⟨rfl,le_min ?_ ?_⟩
  · simpa [V] using (LinearMap.range J.toLinearMap).finrank_le
  simpa [V] using J.toLinearMap.finrank_range_le

theorem compressed {A : Type*} {sketch : A → Dual ℝ (V D)} {c : A → I → ℝ}
    (hs : ∀ a, sketch a = ∑ i, c a i • entryRow J i) :
    finrank ℝ (Submodule.span ℝ (Set.range sketch)) ≤ finrank ℝ (LinearMap.range J.toLinearMap) ∧
    (∀ v, J v = 0 → ∀ a, sketch a v = 0) := by
  classical
  constructor
  · rw [← LinearMap.finrank_range_dualMap_eq_finrank_range,← rowSpan]
    apply Submodule.finrank_mono
    apply Submodule.span_le.mpr
    rintro _ ⟨a,rfl⟩
    rw [hs a]
    exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _
      (Submodule.subset_span (Set.mem_range_self i)))
  intro v hv a
  rw [hs a,LinearMap.sum_apply]
  apply sum_eq_zero
  intro i _
  change c a i * J v i = 0
  simp [hv]

end RenewableSelfRevision.HistoricalGradientAudit

import RenewableSelfRevision.Coefficient.Full

/-!
# Equality of the two pressure infima

The positive spill weight converts a full-current price into a penalty for any
spill on the forced coordinates. Taking the number of blocks to infinity at
fixed penalty removes the bounded terminal factor. Then arbitrarily large
penalties recover the sectional pressure. The opposite inequality uses only
the linear factorization of the excluded mark component.
-/

namespace RenewableSelfRevision.Coefficient
open Filter Set MeasureTheory RenewableSelfRevision.Wiener RenewableSelfRevision.LogConcave
open scoped NNReal Topology InnerProductSpace

variable {ι E I F V : Type*} [Fintype I] [Fintype F] [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (R : I ⊕ F → E →L[ℝ] ℝ) (L : (ι → ℝ) →L[ℝ] E) (H : E →L[ℝ] V)
    {G : Set (I ⊕ F → ℝ)} {T γ : ℝ}

noncomputable def priceMap : V →ₗ[ℝ] (E →L[ℝ] ℝ) where
  toFun z := (innerSL ℝ z).comp H
  map_add' z v := by ext x; exact inner_add_left _ _ _
  map_smul' a z := by ext x; exact real_inner_smul_left _ _ _

noncomputable def jointRate (G : Set (I ⊕ F → ℝ)) :=
  ⨅ z : V, allPressure R L G (priceMap H z)

variable [FiniteDimensional ℝ V]

noncomputable def sectionalRate (G : Set (I ⊕ F → ℝ)) :=
  ⨅ z : residual R L H, pressure R (priceMap (projectedMark R L H) z) L G

omit [Fintype I] [Fintype F] in
theorem excluded_price (z : V) :
    ∃ a : (I → ℝ) →ₗ[ℝ] ℝ, ∀ v, priceMap H z (L v) =
      priceMap (projectedMark R L H) ((residual R L H).orthogonalProjection z) (L v) +
      a (forcedObs R (L v)) := by
  obtain ⟨D,hD⟩ := forced_mark_factor (driverForced R L) (driverMark L H)
  refine ⟨(innerₗ V z).comp D, fun v => ?_⟩
  let U := residual R L H
  change ⟪z,H (L v)⟫_ℝ = ⟪U.orthogonalProjection z,U.orthogonalProjection (H (L v))⟫_ℝ +
    ⟪z,D (driverForced R L v)⟫_ℝ
  rw [hD, Submodule.inner_orthogonalProjection_eq_of_mem_left,
    Submodule.coe_orthogonalProjection_apply, Submodule.inner_starProjection_left_eq_right,
    inner_sub_right]
  change ⟪z,H (L v)⟫_ℝ = ⟪z,U.starProjection (H (L v))⟫_ℝ +
    (⟪z,H (L v)⟫_ℝ - ⟪z,U.starProjection (H (L v))⟫_ℝ)
  rw [add_sub_cancel]

omit [Fintype ι] in
theorem spill_price [DecidableEq I] [DecidableEq F] (hs : driverSplit R L H) :
    ∃ (a : (I → ℝ) →ₗ[ℝ] ℝ) (p : V), StrictWeight a ∧
      ∀ z : residual R L H, ∀ n : ℕ, ∀ v,
        priceMap H (z.val + (n:ℝ) • p) (L v) =
          priceMap (projectedMark R L H) z (L v) + (n:ℝ) * a (forcedObs R (L v)) := by
  obtain ⟨a,p,ha,hp⟩ := exists_spill_price hs
  refine ⟨a, (InnerProductSpace.toDual ℝ V).symm p.toContinuousLinearMap,
    strictWeight_of_unit ha, fun z n v => ?_⟩
  change ⟪z.val + (n:ℝ) • _,H (L v)⟫_ℝ =
    ⟪z,(residual R L H).orthogonalProjection (H (L v))⟫_ℝ +
    (n:ℝ) * a (driverForced R L v)
  rw [inner_add_left, real_inner_smul_left, InnerProductSpace.toDual_symm_apply, hp,
    Submodule.inner_orthogonalProjection_eq_of_mem_left]
  rfl

variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]

theorem sectional_le_joint (hd : Downward G) (hn : ∀ g ∈ G, 0 ≤ g)
    (hk : IsCompact G) (hγ : 0 < γ) (hg : (fun _ => γ) ∈ G) :
    sectionalRate R L H G ≤ jointRate R L H G := by
  have hb := pressure_bddBelow R L (priceMap (projectedMark R L H)) hd hn hk.isClosed hγ hg
  refine le_ciInf fun z => ?_
  obtain ⟨a,ha⟩ := excluded_price R L H z
  exact (ciInf_le hb ((residual R L H).orthogonalProjection z)).trans
    (pressure_le_all R L hd hn hk hγ hg ha)





variable [DecidableEq I] [DecidableEq F]

/-- Every residual price admits one mixed section of mass at least the joint
rate exponential. The start in this intermediate estimate may depend on the price. -/
theorem joint_le_block (hs : driverSplit R L H)
    (hd : Downward G) (hn : ∀ g ∈ G, 0 ≤ g)
    (hk : IsCompact G) (hγ : 0 < γ) (hg : (fun _ => γ) ∈ G)
    (hT : 0 < T) (z : residual R L H) :
    jointRate R L H G ≤
      Real.log (sectionSup R (priceMap (projectedMark R L H) z) L G T) / T := by
  obtain ⟨a,p,ha,hp⟩ := spill_price R L H hs
  have hb := pressure_all_bddBelow R L (priceMap H) hd hn hk.isClosed hγ hg
  by_contra! h
  obtain ⟨b,hb₁,hb₂⟩ := exists_between h
  have hm := (Real.log_lt_iff_lt_exp
    (sectionSup_pos R _ L hd hn hk.isClosed hγ hg hT.le)).mp ((div_lt_iff₀ hT).mp hb₁)
  obtain ⟨n,hn'⟩ := (allPressure_penalty R L hd hn hk hγ hg ha hT _ hm).exists
  have hh := hn' _ (hp z n)
  rw [Real.log_exp, mul_div_cancel_right₀ _ hT.ne'] at hh
  exact hb₂.not_ge ((ciInf_le hb _).trans hh)

theorem joint_le_sectional (hs : driverSplit R L H)
    (hd : Downward G) (hn : ∀ g ∈ G, 0 ≤ g)
    (hk : IsCompact G) (hγ : 0 < γ) (hg : (fun _ => γ) ∈ G) :
    jointRate R L H G ≤ sectionalRate R L H G := by
  refine le_ciInf fun z => ge_of_tendsto
    (pressure_tendsto R _ L hd hn hk.isClosed hγ hg) ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with T ht
  exact joint_le_block R L H hs hd hn hk hγ hg ht z

/-- The Brownian rate with all resources reflected, minimized over every
original price, equals the sectional rate minimized over residual prices. -/
theorem pressure_infima_eq (hs : driverSplit R L H)
    (hd : Downward G) (hn : ∀ g ∈ G, 0 ≤ g)
    (hk : IsCompact G) (hγ : 0 < γ) (hg : (fun _ => γ) ∈ G) :
    jointRate R L H G = sectionalRate R L H G :=
  le_antisymm (joint_le_sectional R L H hs hd hn hk hγ hg)
    (sectional_le_joint R L H hd hn hk hγ hg)

/-- The lower-bound construction may use this one section for every price,
without compactifying price space or making any nonsingularity assumption. -/
theorem joint_common_start (hs : driverSplit R L H) (hG : Convex ℝ G)
    (hd : Downward G) (hn : ∀ g ∈ G, 0 ≤ g)
    (hk : IsCompact G) (hγ : 0 < γ) (hg : (fun _ => γ) ∈ G) (hT : 0 < T) :
    ∃ x ∈ startDomain G, ∀ z : residual R L H,
      Real.exp (jointRate R L H G * T) ≤ sectionMass R (priceMap (projectedMark R L H) z) L G T x := by
  have hz : (0 : I ⊕ F → ℝ) ∈ G := hd _ hg _ le_rfl (fun _ => hγ.le)
  refine wiener_common_start R L _ hT.le hG hd hn hk hz (fun z => ?_)
  exact (Real.le_log_iff_exp_le (sectionSup_pos R _ L hd hn hk.isClosed hγ hg hT.le)).mp
    ((le_div_iff₀ hT).mp (joint_le_block R L H hs hd hn hk hγ hg hT z))


end RenewableSelfRevision.Coefficient

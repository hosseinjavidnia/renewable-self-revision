import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.NormedSpace.HahnBanach.Separation
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith

/-!
# Available displacements on a singular covariance support

Write W for the joint support of the resource and centred mark increments.
The three linear maps X, Y, Z on W record the I coordinates, the F coordinates
and the marks, respectively. Their images may have arbitrary rank.
-/

namespace RenewableSelfRevision.Coefficient

open LinearMap
open scoped InnerProductSpace

section Factor

variable {W A V : Type*} [AddCommGroup W] [Module ℝ W]
  [AddCommGroup A] [Module ℝ A] [AddCommGroup V] [Module ℝ V]

/-- Every linear map admits a linear section on its image, extended to the full target. -/
theorem exists_section_on_range (X : W →ₗ[ℝ] A) :
    ∃ r : A →ₗ[ℝ] W, ∀ a ∈ range X, X (r a) = a := by
  obtain ⟨s, hs⟩ := X.rangeRestrict.exists_rightInverse_of_surjective X.range_rangeRestrict
  obtain ⟨r, hr⟩ := s.exists_extend
  refine ⟨r, fun a ha => ?_⟩
  let a' : range X := ⟨a, ha⟩
  have he : r a = s a' := LinearMap.congr_fun hr a'
  rw [he]
  exact congrArg Subtype.val (LinearMap.congr_fun hs a')

/-- The factorisation criterion used both for the spill penalty and for the forced marks. -/
theorem factor_iff (X : W →ₗ[ℝ] A) (Z : W →ₗ[ℝ] V) :
    (∃ h : A →ₗ[ℝ] V, ∀ w, h (X w) = Z w) ↔ ∀ w, X w = 0 → Z w = 0 := by
  constructor
  · rintro ⟨h, hh⟩ w hw
    rw [← hh, hw, map_zero]
  · intro hk
    obtain ⟨r, hr⟩ := exists_section_on_range X
    refine ⟨Z.comp r, fun w => ?_⟩
    have hz := hk (r (X w) - w) (by rw [map_sub, hr (X w) ⟨w, rfl⟩, sub_self])
    exact sub_eq_zero.mp ((map_sub Z _ _).symm.trans hz)

end Factor

section Marks

variable {W A V : Type*} [AddCommGroup W] [Module ℝ W]
  [AddCommGroup A] [Module ℝ A] [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Mark directions whose inner products on W are determined by X alone. -/
noncomputable def N₀ (X : W →ₗ[ℝ] A) (Z : W →ₗ[ℝ] V) : Submodule ℝ V :=
  ((ker X).map Z)ᗮ

theorem mem_N₀_iff (X : W →ₗ[ℝ] A) (Z : W →ₗ[ℝ] V) (ξ : V) :
    ξ ∈ N₀ X Z ↔ ∃ h : A →ₗ[ℝ] ℝ, ∀ w, h (X w) = ⟪ξ, Z w⟫_ℝ := by
  change _ ↔ ∃ h : A →ₗ[ℝ] ℝ, ∀ w, h (X w) = ((innerₗ V ξ).comp Z) w
  rw [factor_iff, N₀, Submodule.mem_orthogonal]
  constructor
  · intro h w hw
    change ⟪ξ, Z w⟫_ℝ = 0
    rw [real_inner_comm]
    exact h _ ⟨w, hw, rfl⟩
  · rintro h _ ⟨w, hw, rfl⟩
    rw [real_inner_comm]
    exact h w hw

variable [FiniteDimensional ℝ V]

/-- The residual directions are exactly the marks attainable with zero I displacement. -/
theorem reachable_iff (X : W →ₗ[ℝ] A) (Z : W →ₗ[ℝ] V) (v : V) :
    v ∈ (N₀ X Z)ᗮ ↔ ∃ w, X w = 0 ∧ Z w = v := by
  rw [N₀, Submodule.orthogonal_orthogonal]
  exact Submodule.mem_map

/-- A single linear choice of lift for all residual marks. -/
theorem exists_mark_section (X : W →ₗ[ℝ] A) (Z : W →ₗ[ℝ] V) :
    ∃ r : V →ₗ[ℝ] W, (∀ v, X (r v) = 0) ∧ (∀ v ∈ (N₀ X Z)ᗮ, Z (r v) = v) := by
  obtain ⟨s, hs⟩ := exists_section_on_range (Z.comp (ker X).subtype)
  refine ⟨(ker X).subtype.comp s, fun v => (s v).property, fun v hv => ?_⟩
  obtain ⟨w, hX, hZ⟩ := (reachable_iff X Z v).mp hv
  exact hs v ⟨⟨w, hX⟩, hZ⟩

end Marks


section Separation

variable {F : Type*} [Fintype F] [DecidableEq F]

/-- A coordinate vector in the real resource space. -/
noncomputable def unitCoord {D : Type*} [DecidableEq D] (j : D) : D → ℝ :=
  Pi.single j (1 : ℝ)

/-- Geometric separation of a linear subspace from the open negative orthant. -/
theorem separate_negative_orthant (L : Submodule ℝ (F → ℝ))
    (hL : ¬∃ x ∈ L, ∀ j, x j < 0) :
    ∃ b : (F → ℝ) →ₗ[ℝ] ℝ, (∀ x ∈ L, b x = 0) ∧
        (∀ j, 0 ≤ b (unitCoord j)) ∧ ∃ j, 0 < b (unitCoord j) := by
  let S := ⋂ j : F, {x : F → ℝ | x j < 0}
  have hs : Convex ℝ S := by
    apply convex_iInter
    intro j
    exact convex_halfSpace_lt (LinearMap.proj j : (F → ℝ) →ₗ[ℝ] ℝ).isLinear 0
  have ho : IsOpen S :=
    isOpen_iInter_of_finite fun j => isOpen_lt (continuous_apply j) continuous_const
  have hd : Disjoint S (L : Set (F → ℝ)) := by
    refine Set.disjoint_left.mpr fun x hx hxL => hL ⟨x, hxL, ?_⟩
    exact fun j => Set.mem_iInter.mp hx j
  obtain ⟨b, c, hb, hc⟩ := geometric_hahn_banach_open hs ho L.convex hd
  have hc0 : c ≤ 0 := (hc 0 L.zero_mem).trans_eq (map_zero b)
  have he : ∀ x ∈ L, b x = 0 := by
    intro x hx
    by_contra hn
    have hu := hc _ (L.smul_mem ((c - 1) / b x) hx)
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hn] at hu
    linarith
  have h1 : 0 < b 1 := by
    have hm := hb (-1) (Set.mem_iInter.mpr fun j => by
      change ((-1 : F → ℝ) j) < 0
      simp)
    rw [map_neg] at hm
    linarith
  refine ⟨b.toLinearMap, he, ?_, ?_⟩
  · intro j
    change 0 ≤ b (unitCoord j)
    by_contra! h
    let t := (b 1 + 1) / b (unitCoord j)
    have ht : t < 0 := div_neg_of_pos_of_neg (by linarith) h
    have hx : -1 + t • unitCoord j ∈ S := by
      refine Set.mem_iInter.mpr fun i => ?_
      change (-1 + t • unitCoord j) i < 0
      by_cases hij : i = j
      · simpa [unitCoord, Pi.single_apply, hij] using (show -1 + t < 0 by linarith)
      · simp [unitCoord, hij]
    have hu := hb _ hx
    rw [map_add, map_neg, map_smul, smul_eq_mul, show t * b (unitCoord j) = b 1 + 1 from
      div_mul_cancel₀ _ h.ne] at hu
    linarith
  · by_contra! h
    have hz : b (∑ j : F, unitCoord j) ≤ 0 := by
      rw [map_sum]
      exact Finset.sum_nonpos fun j _ => h j
    have hu : ∑ j : F, unitCoord j = (1 : F → ℝ) := Finset.univ_sum_single (1 : F → ℝ)
    exact h1.not_ge (hu ▸ hz)

end Separation


section Support

variable {W I F V : Type*} [AddCommGroup W] [Module ℝ W]
  [AddCommGroup V] [Module ℝ V] [DecidableEq I] [DecidableEq F]

/-- A nonnegative resource weight annihilating the zero-mark subspace. -/
def IsSpillWeight (X : W →ₗ[ℝ] (I → ℝ)) (Y : W →ₗ[ℝ] (F → ℝ)) (Z : W →ₗ[ℝ] V)
    (a : (I → ℝ) →ₗ[ℝ] ℝ) (b : (F → ℝ) →ₗ[ℝ] ℝ) : Prop :=
  (∀ i, 0 ≤ a (unitCoord i)) ∧ (∀ j, 0 ≤ b (unitCoord j)) ∧
  ∀ w, Z w = 0 → a (X w) + b (Y w) = 0

/-- I is precisely the union of supports of all nonnegative annihilators.
The two clauses give coverage on I and zero coefficients on F. -/
def IsSupportSplit (X : W →ₗ[ℝ] (I → ℝ)) (Y : W →ₗ[ℝ] (F → ℝ)) (Z : W →ₗ[ℝ] V) : Prop :=
  (∀ i, ∃ a b, IsSpillWeight X Y Z a b ∧ 0 < a (unitCoord i)) ∧
  ∀ a b, IsSpillWeight X Y Z a b → ∀ j, b (unitCoord j) = 0

variable [Fintype I] [Fintype F]
  {X : W →ₗ[ℝ] (I → ℝ)} {Y : W →ₗ[ℝ] (F → ℝ)} {Z : W →ₗ[ℝ] V}

/-- One weight is strictly positive on every forced coordinate at once. Its weighted
resource displacement throughout the support equals a linear function of the marks. -/
theorem exists_spill_price (h : IsSupportSplit X Y Z) :
    ∃ (a : (I → ℝ) →ₗ[ℝ] ℝ) (p : V →ₗ[ℝ] ℝ),
      (∀ i, 0 < a (unitCoord i)) ∧ ∀ w, a (X w) = p (Z w) := by
  choose a b hweight hpos using h.1
  have hb (i : I) (y : F → ℝ) : b i y = 0 := by
    rw [← Finset.univ_sum_single y]
    rw [map_sum]
    apply Finset.sum_eq_zero
    intro j _
    have hj : Pi.single j (y j) = (y j) • unitCoord j := by
      ext k
      simp [unitCoord, Pi.single_apply, mul_ite]
    rw [hj, map_smul, h.2 _ _ (hweight i) j, smul_zero]
  let a' := ∑ i, a i
  have hpos' (i : I) : 0 < a' (unitCoord i) := by
    unfold a'
    rw [LinearMap.sum_apply]
    exact Finset.sum_pos' (fun j _ => (hweight j).1 i) ⟨i, Finset.mem_univ _, hpos i⟩
  have hzero (w : W) (hw : Z w = 0) : (a'.comp X) w = 0 := by
    change a' (X w) = 0
    unfold a'
    rw [LinearMap.sum_apply]
    apply Finset.sum_eq_zero
    intro i _
    have he := (hweight i).2.2 w hw
    rwa [hb, add_zero] at he
  obtain ⟨p, hp⟩ := (factor_iff Z (a'.comp X)).mpr hzero
  exact ⟨a', p, hpos', fun w => (hp w).symm⟩

/-- There is a simultaneous strictly negative displacement on F, preserving both
the I coordinates and the marks. Empty coordinate sets are permitted. -/
theorem exists_drain (h : IsSupportSplit X Y Z) :
    ∃ w, X w = 0 ∧ Z w = 0 ∧ ∀ j, Y w j < 0 := by
  by_contra hn
  let L := ((ker X) ⊓ (ker Z)).map Y
  have hL : ¬∃ y ∈ L, ∀ j, y j < 0 := by
    rintro ⟨_, ⟨w, ⟨hx, hz⟩, rfl⟩, hy⟩
    exact hn ⟨w, hx, hz, hy⟩
  obtain ⟨b, hb, hbn, j, hj⟩ := separate_negative_orthant L hL
  let X' := X.comp (ker Z).subtype
  let Y' := Y.comp (ker Z).subtype
  have hk : ∀ w, X' w = 0 → (b.comp Y') w = 0 := by
    intro w hw
    exact hb (Y' w) ⟨w.val, ⟨hw, w.property⟩, rfl⟩
  obtain ⟨a, ha⟩ := (factor_iff X' (b.comp Y')).mpr hk
  obtain ⟨a₀, p, hpos, hp⟩ := exists_spill_price h
  obtain ⟨t, ht⟩ := (Set.finite_range fun i => a (unitCoord i) / a₀ (unitCoord i)).bddAbove
  have hnew : IsSpillWeight X Y Z (t • a₀ - a) b := by
    refine ⟨fun i => ?_, hbn, fun w hw => ?_⟩
    · have hle : a (unitCoord i) / a₀ (unitCoord i) ≤ t := ht ⟨i, rfl⟩
      change 0 ≤ t * a₀ (unitCoord i) - a (unitCoord i)
      exact sub_nonneg.mpr ((div_le_iff₀ (hpos i)).mp hle)
    · have he : a (X w) = b (Y w) := ha ⟨w, hw⟩
      change t * a₀ (X w) - a (X w) + b (Y w) = 0
      rw [hp, hw, map_zero, he, mul_zero, zero_sub, neg_add_cancel]
  exact hj.ne' (h.2 _ _ hnew j)

end Support


section Uniform

variable {W I F V : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [Fintype I] [Fintype F] [DecidableEq I] [DecidableEq F]
  {X : W →ₗ[ℝ] (I → ℝ)} {Y : W →ₗ[ℝ] (F → ℝ)} {Z : W →ₗ[ℝ] V}

/-- Available displacements with a uniform norm bound over every bounded ball of residual
marks. The target amount R can be arbitrarily large, independently of the ball radius M. -/
theorem available_displacements (h : IsSupportSplit X Y Z) (R M : ℝ) :
    ∃ C : ℝ, ∀ v ∈ (N₀ X Z)ᗮ, ‖v‖ ≤ M →
      ∃ w, X w = 0 ∧ Z w = v ∧ (∀ j, Y w j < -R) ∧ ‖w‖ ≤ C := by
  obtain ⟨r, hrX, hrZ⟩ := exists_mark_section X Z
  obtain ⟨u, huX, huZ, huY⟩ := exists_drain h
  let r' := LinearMap.toContinuousLinearMap r
  let f := LinearMap.toContinuousLinearMap (Y.comp r)
  let A := ‖f‖ * M
  obtain ⟨s, hs⟩ := (Set.finite_range fun j => (R + A) / (-Y u j)).bddAbove
  let t := s + 1
  refine ⟨‖r'‖ * M + ‖t • u‖, fun v hv hvm => ?_⟩
  refine ⟨r v + t • u, ?_, ?_, fun j => ?_, ?_⟩
  · rw [map_add, map_smul, hrX, huX, smul_zero, add_zero]
  · rw [map_add, map_smul, hrZ v hv, huZ, smul_zero, add_zero]
  · have hs' : (R + A) / (-Y u j) ≤ s := hs ⟨j, rfl⟩
    have ht : (R + A) / (-Y u j) < t := hs'.trans_lt (lt_add_one _)
    have hmul := (div_lt_iff₀ (neg_pos.mpr (huY j))).mp ht
    have hbound : Y (r v) j ≤ A := calc
      Y (r v) j ≤ ‖f v j‖ := le_abs_self _
      _ ≤ ‖f v‖ := norm_le_pi_norm (f v) j
      _ ≤ ‖f‖ * ‖v‖ := f.le_opNorm v
      _ ≤ A := mul_le_mul_of_nonneg_left hvm (norm_nonneg _)
    rw [map_add, map_smul]
    change Y (r v) j + t * Y u j < -R
    linarith
  · refine (norm_add_le _ _).trans (add_le_add_right ?_ _)
    exact (r'.le_opNorm v).trans (mul_le_mul_of_nonneg_left hvm (norm_nonneg _))

/-- Reachability of any specified residual mark with arbitrarily negative F displacement. -/
theorem displacement_iff (h : IsSupportSplit X Y Z) (R : ℝ) (v : V) :
    v ∈ (N₀ X Z)ᗮ ↔ ∃ w, X w = 0 ∧ Z w = v ∧ ∀ j, Y w j < -R := by
  constructor
  · intro hv
    obtain ⟨_, hc⟩ := available_displacements h R ‖v‖
    obtain ⟨w, hx, hz, hy, _⟩ := hc v hv le_rfl
    exact ⟨w, hx, hz, hy⟩
  · rintro ⟨w, hx, hz, _⟩
    exact (reachable_iff X Z v).mpr ⟨w, hx, hz⟩

end Uniform


section Closing

variable {W I F V : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {X : W →ₗ[ℝ] (I → ℝ)} {Y : W →ₗ[ℝ] (F → ℝ)} {Z : W →ₗ[ℝ] V}

/-- The entire forced mark vector, rather than a single functional, factors through X. -/
theorem forced_mark_factor (X : W →ₗ[ℝ] (I → ℝ)) (Z : W →ₗ[ℝ] V) :
    ∃ D : (I → ℝ) →ₗ[ℝ] V, ∀ w, D (X w) = Z w - (N₀ X Z)ᗮ.starProjection (Z w) := by
  let P := (N₀ X Z)ᗮ.starProjection.toLinearMap
  change ∃ D : (I → ℝ) →ₗ[ℝ] V, ∀ w, D (X w) = (Z - P.comp Z) w
  rw [factor_iff]
  intro w hw
  change Z w - (N₀ X Z)ᗮ.starProjection (Z w) = 0
  exact sub_eq_zero.mpr (Submodule.starProjection_eq_self_iff.mpr
    ((reachable_iff X Z (Z w)).mpr ⟨w, hw, rfl⟩)).symm

variable [Fintype I] [Fintype F] [DecidableEq I] [DecidableEq F]

/-- A uniformly bounded chord can simultaneously correct an attainable I offset, make the
projected mark any desired bounded residual vector, and drive every F resource down. -/
theorem closing_displacements (h : IsSupportSplit X Y Z) (R M : ℝ) :
    ∃ C : ℝ, ∀ x ∈ range X, ‖x‖ ≤ M → ∀ v ∈ (N₀ X Z)ᗮ, ‖v‖ ≤ M →
      ∃ w, X w = x ∧ (N₀ X Z)ᗮ.starProjection (Z w) = v ∧
        (∀ j, Y w j < -R) ∧ ‖w‖ ≤ C := by
  obtain ⟨r, hr⟩ := exists_section_on_range X
  let r' := LinearMap.toContinuousLinearMap r
  let f := LinearMap.toContinuousLinearMap (Y.comp r)
  let U := (N₀ X Z)ᗮ
  let g := LinearMap.toContinuousLinearMap (U.starProjection.toLinearMap.comp (Z.comp r))
  obtain ⟨C, hC⟩ := available_displacements h (R + ‖f‖ * M) (M + ‖g‖ * M)
  refine ⟨‖r'‖ * M + C, fun x hx hxm v hv hvm => ?_⟩
  have hmem : v - g x ∈ U := U.sub_mem hv (U.starProjection_apply_mem _)
  have hnorm : ‖v - g x‖ ≤ M + ‖g‖ * M :=
    (norm_sub_le _ _).trans (add_le_add hvm ((g.le_opNorm x).trans
      (mul_le_mul_of_nonneg_left hxm (norm_nonneg _))))
  obtain ⟨u, hX, hZ, hY, hu⟩ := hC _ hmem hnorm
  refine ⟨r x + u, ?_, ?_, fun j => ?_, ?_⟩
  · rw [map_add, hr x hx, hX, add_zero]
  · change U.starProjection (Z (r x + u)) = v
    rw [map_add, map_add, hZ, Submodule.starProjection_eq_self_iff.mpr hmem]
    exact add_sub_cancel _ _
  · have hb : Y (r x) j ≤ ‖f‖ * M := calc
      Y (r x) j ≤ ‖f x j‖ := le_abs_self _
      _ ≤ ‖f x‖ := norm_le_pi_norm (f x) j
      _ ≤ ‖f‖ * ‖x‖ := f.le_opNorm x
      _ ≤ ‖f‖ * M := mul_le_mul_of_nonneg_left hxm (norm_nonneg _)
    rw [map_add, Pi.add_apply]
    linarith [hY j]
  · exact (norm_add_le _ _).trans (add_le_add ((r'.le_opNorm x).trans
      (mul_le_mul_of_nonneg_left hxm (norm_nonneg _))) hu)

end Closing

end RenewableSelfRevision.Coefficient

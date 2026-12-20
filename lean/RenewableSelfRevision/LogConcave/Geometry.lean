import RenewableSelfRevision.Coefficient.Reflection
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.Algebra.Order.Field

/-!
# Mesh geometry for constrained resources

For one test choose the current time and one prefix time per free resource.
The free coordinate uses the positive part of the corresponding increment.
Requiring every such test is equivalent to reflection, because the minimum time for
each coordinate can be chosen independently. The joint test is continuous in the times.
-/

namespace RenewableSelfRevision.LogConcave
open Set Topology RenewableSelfRevision.Coefficient

variable {I F : Type*}

/-- Forced coordinates are affine. All other coordinates are clipped below at zero. -/
def mixedClip (v : I ⊕ F → ℝ) : I ⊕ F → ℝ
  | .inl i => v (.inl i)
  | .inr j => max 0 (v (.inr j))

theorem mixedClip_continuous : Continuous (mixedClip (I := I) (F := F)) := by
  apply continuous_pi
  rintro (i | j)
  · exact continuous_apply _
  · exact continuous_const.max (continuous_apply _)

/-- The preimage of a downward convex region under this partial clipping map is convex. -/
theorem mixedClip_convex {G : Set (I ⊕ F → ℝ)} (hG : Convex ℝ G) (hd : Downward G)
    (hn : ∀ g ∈ G, 0 ≤ g) : Convex ℝ (mixedClip ⁻¹' G) := by
  intro u hu v hv a b ha hb hab
  have hc := hG (show mixedClip u ∈ G from hu) (show mixedClip v ∈ G from hv) ha hb hab
  apply hd _ hc
  · rintro (i | j)
    · exact hn _ hc (.inl i)
    · exact le_max_left _ _
  · rintro (i | j)
    · exact le_rfl
    · refine max_le (hn _ hc (.inr j)) ?_
      exact add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) ha)
        (mul_le_mul_of_nonneg_left (le_max_right _ _) hb)

section Mesh

variable {E K : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Every mesh event is an intersection of partially clipped linear tests.
In applications E stacks the initial forced coordinates and sampled increments. -/
def meshConstraint (G : Set (I ⊕ F → ℝ)) (R : K → E →ₗ[ℝ] (I ⊕ F → ℝ)) : Set E :=
  ⋂ k, (R k) ⁻¹' (mixedClip ⁻¹' G)

theorem meshConstraint_convex {G : Set (I ⊕ F → ℝ)} (hG : Convex ℝ G)
    (hd : Downward G) (hn : ∀ g ∈ G, 0 ≤ g) (R : K → E →ₗ[ℝ] (I ⊕ F → ℝ)) :
    Convex ℝ (meshConstraint G R) :=
  convex_iInter fun k => (mixedClip_convex hG hd hn).linear_preimage (R k)

theorem meshConstraint_closed {G : Set (I ⊕ F → ℝ)} (hc : IsClosed G)
    (R : K → E →ₗ[ℝ] (I ⊕ F → ℝ)) (hr : ∀ k, Continuous (R k)) :
    IsClosed (meshConstraint G R) :=
  isClosed_iInter fun k => (hc.preimage mixedClip_continuous).preimage (hr k)

theorem meshConstraint_nonempty {G : Set (I ⊕ F → ℝ)} (h0 : 0 ∈ G)
    (R : K → E →ₗ[ℝ] (I ⊕ F → ℝ)) : (meshConstraint G R).Nonempty := by
  refine ⟨0, mem_iInter.mpr fun k => ?_⟩
  have he : mixedClip (0 : I ⊕ F → ℝ) = 0 := by
    ext i
    cases i <;> simp [mixedClip]
  exact (show mixedClip (R k 0) ∈ G by rwa [map_zero, he])

end Mesh

/-- A tuple of one observation time and one earlier time for every free coordinate. -/
def timeSet (F : Type*) (T : ℝ) : Set (ℝ × (F → ℝ)) :=
  {p | p.1 ∈ Icc 0 T ∧ ∀ j, p.2 j ∈ Icc 0 p.1}

def testVector (y : I → ℝ) (w : ℝ → I ⊕ F → ℝ) (p : ℝ × (F → ℝ)) : I ⊕ F → ℝ
  | .inl i => y i + w p.1 (.inl i)
  | .inr j => w p.1 (.inr j) - w (p.2 j) (.inr j)

theorem testVector_continuous (y : I → ℝ) {w : ℝ → I ⊕ F → ℝ} (hw : Continuous w) :
    Continuous (testVector y w) := by
  apply continuous_pi
  rintro (i | j)
  · exact continuous_const.add ((continuous_apply _).comp (hw.comp continuous_fst))
  · exact ((continuous_apply _).comp (hw.comp continuous_fst)).sub
      ((continuous_apply _).comp (hw.comp ((continuous_apply _).comp continuous_snd)))



section Paths

variable {T : ℝ} {w : ℝ → I ⊕ F → ℝ} {G : Set (I ⊕ F → ℝ)}

/-- The actual mixed reflected path, with free coordinates starting full. -/
noncomputable def mixedPath (y : I → ℝ) (w : ℝ → I ⊕ F → ℝ) (t : ℝ) : I ⊕ F → ℝ
  | .inl i => y i + w t (.inl i)
  | .inr j => reflected 0 (w t (.inr j)) ((fun s => w s (.inr j)) '' Icc 0 t)

theorem path_values_bdd (hw : Continuous w) (t : ℝ) (j : F) :
    BddBelow ((fun s => w s (.inr j)) '' Icc 0 t) :=
  (isCompact_Icc.image ((continuous_apply _).comp hw)).bddBelow

/-- At every time, select a minimizing prefix in each free coordinate. -/
theorem realizing_times (hw : Continuous w) (h0 : w 0 = 0)
    (y : I → ℝ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∃ p ∈ timeSet F T, p.1 = t ∧ mixedClip (testVector y w p) = mixedPath y w t := by
  have he (j : F) := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr ht.1)
    (((continuous_apply (Sum.inr j)).comp hw).continuousOn)
  choose u hu hmin using he
  refine ⟨(t, u), ⟨ht, hu⟩, rfl, ?_⟩
  ext i
  cases i with
  | inl i => rfl
  | inr j =>
    change max 0 (w t (.inr j) - w (u j) (.inr j)) =
      reflected 0 (w t (.inr j)) ((fun s => w s (.inr j)) '' Icc 0 t)
    have hB := path_values_bdd hw t j
    have hu0 : w (u j) (.inr j) ≤ w 0 (.inr j) := hmin j (left_mem_Icc.mpr ht.1)
    rw [h0, Pi.zero_apply] at hu0
    apply le_antisymm
    · exact max_le (reflected_nonneg hB ⟨t, right_mem_Icc.mpr ht.1, rfl⟩ _)
        ((reflected_bounds hB _ _).2 _ ⟨u j, hu j, rfl⟩)
    · rw [reflected_le_iff hB]
      refine ⟨le_trans (by linarith) (le_max_right _ _), ?_⟩
      rintro _ ⟨s, hs, rfl⟩
      exact (sub_le_sub_left (hmin j hs) _).trans (le_max_right _ _)

/-- Testing every tuple is equivalent to testing the coordinatewise reflected path.
A single common minimizing prefix for all free coordinates is unnecessary. -/
theorem mixedPath_iff_tests (hw : Continuous w) (h0 : w 0 = 0)
    (hd : Downward G) (hn : ∀ g ∈ G, 0 ≤ g) (y : I → ℝ) :
    (∀ t ∈ Icc 0 T, mixedPath y w t ∈ G) ↔
      ∀ p ∈ timeSet F T, mixedClip (testVector y w p) ∈ G := by
  constructor
  · intro h p hp
    have hc := h p.1 hp.1
    refine hd _ hc _ ?_ ?_
    · rintro (i | j)
      · exact hn _ hc (.inl i)
      · exact le_max_left _ _
    · rintro (i | j)
      · exact le_rfl
      · exact max_le (hn _ hc (.inr j))
          ((reflected_bounds (path_values_bdd hw p.1 j) _ _).2 _
            ⟨p.2 j, hp.2 j, rfl⟩)
  · intro h t ht
    obtain ⟨p, hp, _, he⟩ := realizing_times hw h0 y ht
    rw [← he]
    exact h p hp

/-- Any dense sequence of admissible tuples gives nested finite tests with exactly
the intended continuous path event as intersection. -/
theorem mixedPath_iff_dense_tests (hw : Continuous w) (h0 : w 0 = 0)
    (hd : Downward G) (hn : ∀ g ∈ G, 0 ≤ g) (hc : IsClosed G) (y : I → ℝ)
    (u : ℕ → timeSet F T) (hu : DenseRange u) :
    (∀ t ∈ Icc 0 T, mixedPath y w t ∈ G) ↔
      ∀ n : ℕ, ∀ k ≤ n, mixedClip (testVector y w (u k).val) ∈ G := by
  rw [mixedPath_iff_tests hw h0 hd hn]
  constructor
  · exact fun h _ k _ => h _ (u k).property
  · intro h p hp
    let A : Set (timeSet F T) := {q | mixedClip (testVector y w q.val) ∈ G}
    have hA : IsClosed A :=
      hc.preimage (mixedClip_continuous.comp ((testVector_continuous y hw).comp
        continuous_subtype_val))
    have hr : range u ⊆ A := by
      rintro _ ⟨k, rfl⟩
      exact h k k le_rfl
    exact (closure_minimal hr hA) (hu ⟨p, hp⟩)

end Paths

end RenewableSelfRevision.LogConcave

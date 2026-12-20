import Mathlib.Analysis.Convex.Basic
import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Scalar reflection from cumulative uses and margins for downward convex tests

The scalar current use is a and B is the set of prefix uses through that time.
This covers finite ordered substeps, polygonal paths and bounded continuous paths.
-/

namespace RenewableSelfRevision.Coefficient

section Reflection

/-- Maximum of the displaced initial deficit and the drawdowns from every prefix use. -/
noncomputable def reflected (x a : ℝ) (B : Set ℝ) : ℝ :=
  sSup (insert (x + a) ((fun r => a - r) '' B))

variable {x y a b d : ℝ} {B D : Set ℝ}

theorem reflected_le_iff (hB : BddBelow B) :
    reflected x a B ≤ b ↔ x + a ≤ b ∧ ∀ r ∈ B, a - r ≤ b := by
  obtain ⟨m, hm⟩ := hB
  have hn : (insert (x + a) ((fun r => a - r) '' B)).Nonempty :=
    ⟨_, Set.mem_insert _ _⟩
  have hu : BddAbove (insert (x + a) ((fun r => a - r) '' B)) := by
    refine ⟨max (x + a) (a - m), ?_⟩
    rintro _ (rfl | ⟨r, hr, rfl⟩)
    · exact le_max_left _ _
    · exact (sub_le_sub_left (hm hr) _).trans (le_max_right _ _)
  rw [reflected, csSup_le_iff hu hn]
  constructor
  · intro h
    exact ⟨h _ (Set.mem_insert _ _), fun r hr => h _ (Or.inr ⟨r, hr, rfl⟩)⟩
  · rintro ⟨h, h'⟩ _ (rfl | ⟨r, hr, rfl⟩)
    · exact h
    · exact h' r hr

theorem reflected_bounds (hB : BddBelow B) (x a : ℝ) :
    x + a ≤ reflected x a B ∧ ∀ r ∈ B, a - r ≤ reflected x a B :=
  (reflected_le_iff hB).mp le_rfl

theorem reflected_nonneg (hB : BddBelow B) (ha : a ∈ B) (x : ℝ) :
    0 ≤ reflected x a B := by
  simpa only [sub_self] using (reflected_bounds hB x a).2 a ha

/-- The substep recurrence is the special case of a one-point prefix history. -/
theorem reflected_singleton (x a : ℝ) : reflected x a {a} = max 0 (x + a) := by
  apply le_antisymm
  · rw [reflected_le_iff bddBelow_singleton]
    exact ⟨le_max_right _ _, by simp⟩
  · exact max_le (reflected_nonneg bddBelow_singleton (Set.mem_singleton _) _)
      (reflected_bounds bddBelow_singleton _ _).1

theorem shifted_bddBelow (hD : BddBelow D) (a : ℝ) :
    BddBelow ((fun r => a + r) '' D) := by
  obtain ⟨c, hc⟩ := hD
  refine ⟨a + c, ?_⟩
  rintro _ ⟨r, hr, rfl⟩
  exact add_le_add_left (hc hr) _

/-- Concatenation is exact. The second block starts at the actual first reflected endpoint. -/
theorem reflected_join (hB : BddBelow B) (hD : BddBelow D) (x a d : ℝ) :
    reflected x (a + d) (B ∪ ((fun r => a + r) '' D)) =
      reflected (reflected x a B) d D := by
  have hu := hB.union (shifted_bddBelow hD a)
  apply le_antisymm
  · obtain ⟨h₁, h₂⟩ := reflected_bounds hB x a
    obtain ⟨h₃, h₄⟩ := reflected_bounds hD (reflected x a B) d
    rw [reflected_le_iff hu]
    refine ⟨by linarith, ?_⟩
    rintro r (hr | ⟨s, hs, rfl⟩)
    · linarith [h₂ r hr]
    · linarith [h₄ s hs]
  · obtain ⟨h₁, h₂⟩ := reflected_bounds hu x (a + d)
    rw [reflected_le_iff hD, ← le_sub_iff_add_le, reflected_le_iff hB]
    refine ⟨⟨by linarith, fun r hr => ?_⟩, fun s hs => ?_⟩
    · linarith [h₂ r (Or.inl hr)]
    · linarith [h₂ (a + s) (Or.inr ⟨s, hs, rfl⟩)]

theorem reflected_mono (hB : BddBelow B) (hxy : x ≤ y) (a : ℝ) :
    reflected x a B ≤ reflected y a B := by
  obtain ⟨h, h'⟩ := reflected_bounds hB y a
  exact (reflected_le_iff hB).mpr ⟨(add_le_add_right hxy _).trans h, h'⟩

/-- A nonnegative unreflected artificial path dominates the true path from full. -/
theorem reflected_le_artificial (hB : BddBelow B) (hx : 0 ≤ x)
    (hpath : ∀ r ∈ B, 0 ≤ x + r) (a : ℝ) : reflected 0 a B ≤ x + a := by
  exact (reflected_le_iff hB).mpr ⟨by linarith, fun r hr => by linarith [hpath r hr]⟩

theorem reflected_no_spill_iff (hB : BddBelow B) (x a : ℝ) :
    reflected x a B = x + a ↔ ∀ r ∈ B, 0 ≤ x + r := by
  constructor
  · intro h r hr
    linarith [(reflected_bounds hB x a).2 r hr]
  · intro h
    exact le_antisymm ((reflected_le_iff hB).mpr
      ⟨le_rfl, fun r hr => by linarith [h r hr]⟩) (reflected_bounds hB x a).1


/-- A one-sided bound suffices to compare the physical and artificial cumulative paths. -/
theorem reflected_stability (hB : BddBelow B) (hD : BddBelow D) {ε δ : ℝ}
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hx : x ≤ y + ε) (ha : a ≤ d + δ)
    (hprefix : ∀ r ∈ B, ∃ s ∈ D, s ≤ r + δ) :
    reflected x a B ≤ reflected y d D + ε + 2 * δ := by
  obtain ⟨h, h'⟩ := reflected_bounds hD y d
  rw [reflected_le_iff hB]
  refine ⟨by linarith, fun r hr => ?_⟩
  obtain ⟨s, hs, hsr⟩ := hprefix r hr
  linarith [h' s hs]

/-- Initial errors cost at most their own size. Whole-history path errors cost twice
their size, independently of the number of joins or substeps. -/
theorem reflected_lipschitz {T : Type*} (w v : T → ℝ)
    (hw : BddBelow (Set.range w)) (hv : BddBelow (Set.range v))
    {ε δ : ℝ} (hx : |x - y| ≤ ε) (hpath : ∀ t, |w t - v t| ≤ δ) (t : T) :
    |reflected x (w t) (Set.range w) - reflected y (v t) (Set.range v)| ≤ ε + 2 * δ := by
  have he := (abs_nonneg _).trans hx
  have hd := (abs_nonneg _).trans (hpath t)
  have hxy := abs_le.mp hx
  have ht := abs_le.mp (hpath t)
  have h₁ := reflected_stability hw hv he hd (x := x) (y := y) (a := w t) (d := v t)
    (by linarith) (by linarith) (by
      rintro _ ⟨i, rfl⟩
      exact ⟨v i, Set.mem_range_self i, by linarith [(abs_le.mp (hpath i)).1]⟩)
  have h₂ := reflected_stability hv hw he hd (x := y) (y := x) (a := v t) (d := w t)
    (by linarith) (by linarith) (by
      rintro _ ⟨i, rfl⟩
      exact ⟨w i, Set.mem_range_self i, by linarith [(abs_le.mp (hpath i)).2]⟩)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Synchronized combinations of driving paths have reflected deficits bounded above
by the same combinations of reflected deficits. Used for convexity of the mesh event. -/
theorem reflected_convex {T : Type*} (w v : T → ℝ)
    (hw : BddBelow (Set.range w)) (hv : BddBelow (Set.range v))
    {α β : ℝ} (ha : 0 ≤ α) (hb : 0 ≤ β) (x y : ℝ) (t : T) :
    reflected (α * x + β * y) (α * w t + β * v t)
        (Set.range fun s => α * w s + β * v s) ≤
      α * reflected x (w t) (Set.range w) + β * reflected y (v t) (Set.range v) := by
  have hB : BddBelow (Set.range fun s => α * w s + β * v s) := by
    obtain ⟨c, hc⟩ := hw
    obtain ⟨e, he⟩ := hv
    refine ⟨α * c + β * e, ?_⟩
    rintro _ ⟨s, rfl⟩
    exact add_le_add (mul_le_mul_of_nonneg_left (hc (Set.mem_range_self s)) ha)
      (mul_le_mul_of_nonneg_left (he (Set.mem_range_self s)) hb)
  obtain ⟨h₁, h₂⟩ := reflected_bounds hw x (w t)
  obtain ⟨h₃, h₄⟩ := reflected_bounds hv y (v t)
  rw [reflected_le_iff hB]
  constructor
  · linarith [mul_le_mul_of_nonneg_left h₁ ha, mul_le_mul_of_nonneg_left h₃ hb]
  · rintro _ ⟨s, rfl⟩
    linarith [mul_le_mul_of_nonneg_left (h₂ _ (Set.mem_range_self s)) ha,
      mul_le_mul_of_nonneg_left (h₄ _ (Set.mem_range_self s)) hb]

/-- Along a straight sufficiently negative chord, free reflected deficits lie below
the interpolation from the present state to zero. -/
theorem reflected_drain_chord {l t : ℝ} (hx : 0 ≤ x) (hl : l ≤ -x)
    (ht : 0 ≤ t) (ht' : t ≤ 1) :
    reflected x (t * l) ((fun s : ℝ => s * l) '' Set.Icc 0 t) ≤ (1 - t) * x := by
  have hn : l ≤ 0 := by linarith
  have hu : ∀ s ∈ Set.Icc (0 : ℝ) t, t * l ≤ s * l := fun s hs =>
    mul_le_mul_of_nonpos_right hs.2 hn
  have hD : BddBelow ((fun s : ℝ => s * l) '' Set.Icc 0 t) := by
    refine ⟨t * l, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    exact hu s hs
  rw [reflected_le_iff hD]
  refine ⟨by nlinarith, ?_⟩
  rintro _ ⟨s, hs, rfl⟩
  exact (sub_nonpos.mpr (hu s hs)).trans (mul_nonneg (sub_nonneg.mpr ht') hx)

end Reflection


section Margins

variable {I : Type*} {G : Set (I → ℝ)} {x y w : I → ℝ} {γ δ : ℝ}

/-- The order property used by the readiness test, restricted to nonnegative deficits. -/
def Downward (G : Set (I → ℝ)) : Prop :=
  ∀ g ∈ G, ∀ h, 0 ≤ h → h ≤ g → h ∈ G

/-- A one-sided additive margin from a point of the admissible region. -/
def WithinMargin (G : Set (I → ℝ)) (δ : ℝ) (x : I → ℝ) : Prop :=
  ∃ g ∈ G, ∀ i, x i ≤ g i + δ

theorem WithinMargin.of_le_add (hx : WithinMargin G δ x) {ε : ℝ}
    (hy : ∀ i, y i ≤ x i + ε) : WithinMargin G (δ + ε) y := by
  obtain ⟨g, hg, h⟩ := hx
  exact ⟨g, hg, fun i => by linarith [h i, hy i]⟩

/-- Any state bounded above by the interpolation of two permissible states with
the same margin remains within that margin. -/
theorem WithinMargin.interpolate (hx : WithinMargin G δ x) (hy : WithinMargin G δ y)
    (hG : Convex ℝ G) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hw : ∀ i, w i ≤ (1 - t) * x i + t * y i) : WithinMargin G δ w := by
  obtain ⟨a, ha, hxa⟩ := hx
  obtain ⟨b, hb, hyb⟩ := hy
  refine ⟨(1 - t) • a + t • b, hG ha hb (sub_nonneg.mpr ht') ht (by ring), fun i => ?_⟩
  change w i ≤ (1 - t) * a i + t * b i + δ
  linarith [hw i, mul_le_mul_of_nonneg_left (hxa i) (sub_nonneg.mpr ht'),
    mul_le_mul_of_nonneg_left (hyb i) ht]

/-- Box inclusion pays for the additive path error by arbitrarily small capacity slack. -/
theorem WithinMargin.shrink (hx : WithinMargin G δ x) (hx₀ : 0 ≤ x)
    (hG : Convex ℝ G) (hd : Downward G) (hγ : (fun _ => γ) ∈ G)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (hm : t * δ ≤ (1 - t) * γ) :
    t • x ∈ G := by
  obtain ⟨g, hg, h⟩ := hx
  have hc := hG hg hγ ht (sub_nonneg.mpr ht') (by ring)
  refine hd _ hc _ (fun i => mul_nonneg ht (hx₀ i)) (fun i => ?_)
  change t * x i ≤ t * g i + (1 - t) * γ
  linarith [mul_le_mul_of_nonneg_left (h i) ht]

theorem WithinMargin.at_capacity (hx : WithinMargin G δ x) (hx₀ : 0 ≤ x)
    (hG : Convex ℝ G) (hd : Downward G) (hγ : (fun _ => γ) ∈ G)
    {B C : ℝ} (hB : 0 < B) (hC : 0 ≤ C) (hCB : C ≤ B)
    (hm : C * δ ≤ (B - C) * γ) : (C / B) • x ∈ G := by
  refine hx.shrink hx₀ hG hd hγ (div_nonneg hC hB.le) ((div_le_one hB).mpr hCB) ?_
  rw [← div_self hB.ne']
  rw [← sub_div, div_mul_eq_mul_div, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right hm hB.le

end Margins

end RenewableSelfRevision.Coefficient

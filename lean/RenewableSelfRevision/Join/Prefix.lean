import RenewableSelfRevision.Join.Halfline

/-! Prefix estimates on the original closed section. -/
noncomputable section
namespace RenewableSelfRevision.Join
open Markov.Law Coefficient LogConcave Wiener Set
open scoped NNReal
variable {ι I F E : Type*} [Fintype I] [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (R : I ⊕ F → E →L[ℝ] ℝ) (L : (ι → ℝ) →L[ℝ] E)
  {A : Submodule ℝ (I → ℝ)} {S δ : ℝ} (x : I → ℝ)
  {G : Set (I ⊕ F → ℝ)} (u : Offset A F δ) (w : C(ℝ≥0,E))

def goal (x : I → ℝ) (δ : ℝ) : I ⊕ F → ℝ :=
  Sum.elim (fun i => x i + 4*δ) (fun _ => 0)

def target (S : ℝ) := -(pos u + displacement R w S)

omit [Fintype I] in
theorem goal_margin (hd : 0 ≤ δ) (hx : x ∈ startDomain G) :
    WithinMargin G (5*δ) (goal x δ) := by
  refine ⟨_,hx,?_⟩
  rintro (i|j)
  · change x i + 4*δ ≤ x i + 5*δ
    linarith
  · change 0 ≤ 0 + 5*δ
    linarith

omit [Fintype I] in
theorem prefix_margin (hd : 0 ≤ δ) {t : ℝ} (ht : t ∈ Icc 0 S)
    (hw : w ∈ continuousEvent (uses R) G S x) :
    WithinMargin G (5*δ) (trajectory R x u w t) := by
  refine ⟨_,hw t ht,?_⟩
  rintro (i|j)
  · change x i + 4*δ + pos u i + uses R w t (.inl i) ≤ x i + uses R w t (.inl i) + 5*δ
    linarith [(abs_le.mp (pos_bounds u i)).2]
  · exact (trajectory_free_bound R x u w hd t j).trans
      (add_le_add_left (by linarith : δ ≤ 5*δ) _)

omit [Fintype I] in
theorem prefix_low (hn : ∀ y ∈ G, 0 ≤ y) {t : ℝ} (ht : t ∈ Icc 0 S)
    (hw : w ∈ continuousEvent (uses R) G S x) (i : I) :
    3*δ ≤ trajectory R x u w t (.inl i) := by
  have h : 0 ≤ x i + uses R w t (.inl i) := hn _ (hw t ht) (.inl i)
  change 3*δ ≤ x i + 4*δ + pos u i + uses R w t (.inl i)
  linarith [(abs_le.mp (pos_bounds u i)).1]

omit [Fintype I] in
theorem prefix_free_le (hu : ∀ y ∈ G, ∀ j, y j ≤ 1) (hs : 0 ≤ S) (hd : 0 ≤ δ)
    (hw : w ∈ continuousEvent (uses R) G S x) (j : F) :
    trajectory R x u w S (.inr j) ≤ 1+δ :=
  (trajectory_free_bound R x u w hd S j).trans
    (add_le_add_right (hu _ (hw S (right_mem_Icc.mpr hs)) (.inr j)) _)

omit [Fintype I] [Fintype ι] in
theorem target_mem (u : Offset (offsets R L) F δ)
    (hw : w S.toNNReal - w 0 ∈ LinearMap.range L.toLinearMap) :
    target R u w S ∈ offsets R L := by
  obtain ⟨v,hv⟩ := hw
  exact (offsets R L).neg_mem ((offsets R L).add_mem u.property.1.2
    ⟨v,congrArg (forced R) hv⟩)

theorem target_le (hn : ∀ y ∈ G, 0 ≤ y) (hu : ∀ y ∈ G, ∀ j, y j ≤ 1)
    (hs : 0 ≤ S) (hd : δ ≤ 1) (hx : x ∈ startDomain G)
    (hw : w ∈ continuousEvent (uses R) G S x) :
    ‖target R u w S‖ ≤ 2 := by
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 2)).mpr
  intro i
  have hx1 : x i ≤ 1 := hu _ hx (.inl i)
  have hx0 : 0 ≤ x i := hn _ hx (.inl i)
  have ht := hw S (right_mem_Icc.mpr hs)
  have he : x i + uses R w S (.inl i) ≤ 1 := hu _ ht (.inl i)
  have he' : 0 ≤ x i + uses R w S (.inl i) := hn _ ht (.inl i)
  rw [Real.norm_eq_abs]
  change |-(pos u i + uses R w S (.inl i))| ≤ 2
  rw [abs_neg,abs_le]
  constructor <;> linarith [(abs_le.mp (pos_bounds u i)).1,(abs_le.mp (pos_bounds u i)).2]

omit [Fintype I] in
theorem gap_target (S : ℝ) (i : I) :
    goal x δ (.inl (β:=F) i) - trajectory R x u w S (.inl i) = target R u w S i := by
  change x i + 4*δ - (x i + 4*δ + pos u i + uses R w S (.inl i)) =
    -(pos u i + uses R w S (.inl i))
  ring

end RenewableSelfRevision.Join

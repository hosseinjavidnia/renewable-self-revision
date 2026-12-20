import RenewableSelfRevision.Join.Prefix

/-! A perturbed closing chord gives strict margins on both kinds of
coordinates. The initial offset at the free endpoint is carried exactly. -/
noncomputable section
namespace RenewableSelfRevision.Join
open Markov.Law Coefficient LogConcave Wiener Set
open scoped NNReal
variable {I F E : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (R : I ⊕ F → E →L[ℝ] ℝ)
  {A : Submodule ℝ (I → ℝ)} {S δ : ℝ} (x : I → ℝ)
  {G : Set (I ⊕ F → ℝ)} (u : Offset A F δ) (w v : C(ℝ≥0,E)) {l : E}

def follows (δ : ℝ) (l : E) (v : C(ℝ≥0,E)) :=
  ∀ t ∈ Icc (0:ℝ) 1, ∀ k, |uses R v t k - t * R k l| ≤ δ/4

theorem suffix_forced (hs : 0 ≤ S) (hd : 0 ≤ δ) (hn : ∀ y ∈ G, 0 ≤ y)
    (hx : x ∈ startDomain G) (hw : w ∈ continuousEvent (uses R) G S x)
    (hl : forced R l = target R u w S) (hv : follows R δ l v) {t : ℝ}
    (ht : t ∈ Icc 0 1) (i : I) :
    2*δ ≤ trajectory R x u (splice S.toNNReal (w,v)) (S+t) (.inl i) ∧
    trajectory R x u (splice S.toNNReal (w,v)) (S+t) (.inl i) ≤
      (1-t)*trajectory R x u w S (.inl i) + t*goal x δ (.inl (β:=F) i) + δ := by
  have hh : 3*δ ≤ goal x δ (.inl (β:=F) i) := by
    change 3*δ ≤ x i + 4*δ
    linarith [show 0 ≤ x i from hn _ hx (.inl i)]
  have he : R (.inl i) l = target R u w S i := congrFun hl i
  have ha := hv t ht (.inl i)
  rw [he,← gap_target R x] at ha
  have h := forced_chord_tube ht.1 ht.2 (prefix_low R x u w hn (right_mem_Icc.mpr hs) hw i)
    hh ha
  rw [trajectory_force R x u w v hs ht.1]
  exact ⟨le_trans (by linarith) h.1,h.2.trans (add_le_add_left (by linarith) _)⟩

theorem suffix_free (hs : 0 ≤ S) (hd : 0 ≤ δ) (hd' : δ ≤ 1) (hu : ∀ y ∈ G, ∀ j, y j ≤ 1)
    (hw : w ∈ continuousEvent (uses R) G S x)
    (hl : ∀ j, R (.inr j) l < -3) (hv : follows R δ l v) {t : ℝ}
    (ht : t ∈ Icc 0 1) (j : F) :
    trajectory R x u (splice S.toNNReal (w,v)) (S+t) (.inr j) ≤
      (1-t)*trajectory R x u w S (.inr j) + 2*(δ/4) := by
  rw [trajectory_free R x u w v hs ht.1]
  apply reflected_chord_tube (trajectory_free_nn R x u w hs j) _ ht.1 ht.2
    (by positivity) (useHistory_bdd R v t (.inr j)) (hv t ht (.inr j))
  · rintro _ ⟨s,h,rfl⟩
    exact ⟨s,h,hv s ⟨h.1,h.2.trans ht.2⟩ (.inr j)⟩
  · linarith [prefix_free_le R x u w hu hs hd hw j,hl j]

theorem whole_margin (hs : 0 ≤ S) (hd : 0 ≤ δ) (hd' : δ ≤ 1)
    (hn : ∀ y ∈ G, 0 ≤ y) (hu : ∀ y ∈ G, ∀ j, y j ≤ 1) (hc : Convex ℝ G)
    (hx : x ∈ startDomain G) (hw : w ∈ continuousEvent (uses R) G S x)
    (hl : forced R l = target R u w S) (hl' : ∀ j, R (.inr j) l < -3)
    (hv : follows R δ l v) {r : ℝ} (hr : r ∈ Icc 0 (S+1)) :
    WithinMargin G (6*δ) (trajectory R x u (splice S.toNNReal (w,v)) r) ∧
    ∀ i, 2*δ ≤ trajectory R x u (splice S.toNNReal (w,v)) r (.inl i) := by
  rcases le_total r S with h|h
  · rw [trajectory_first R x u w v h]
    have ht : r ∈ Icc 0 S := ⟨hr.1,h⟩
    obtain ⟨y,hy,hy'⟩ := prefix_margin R x u w hd ht hw
    exact ⟨⟨y,hy,fun i => (hy' i).trans (add_le_add_left (by linarith) _)⟩,
      fun i => le_trans (by linarith) (prefix_low R x u w hn ht hw i)⟩
  · obtain ⟨t,ht,rfl⟩ : ∃ t ∈ Icc (0:ℝ) 1, r = S+t :=
      ⟨r-S,⟨sub_nonneg.mpr h,by linarith [hr.2]⟩,by ring⟩
    have hg := suffix_forced R x u w v hs hd hn hx hw hl hv ht
    refine ⟨?_,fun i => (hg i).1⟩
    rw [show 6*δ = 5*δ + δ by ring]
    apply WithinMargin.perturbed_interpolation
      (prefix_margin R x u w hd (right_mem_Icc.mpr hs) hw)
      (goal_margin x hd hx) hc ht.1 ht.2
    rintro (i|j)
    · exact (hg i).2
    · have h' := suffix_free R x u w v hs hd hd' hu hw hl' hv ht j
      simp only [goal,Sum.elim_inr,mul_zero,add_zero]
      exact h'.trans (add_le_add_left (by linarith) _)

variable [Fintype I] [Fintype F]
theorem joined_event (hs : 0 ≤ S) (hd : 0 < δ) (hd' : δ ≤ 1)
    (hn : ∀ y ∈ G, 0 ≤ y) (hu : ∀ y ∈ G, ∀ j, y j ≤ 1) (hc : Convex ℝ G)
    (hx : x ∈ startDomain G) (hw : w ∈ continuousEvent (uses R) G S x)
    (hl : forced R l = target R u w S) (hl' : ∀ j, R (.inr j) l < -3)
    (hv : follows R δ l v) :
    (u,centered (S+1) (splice S.toNNReal (w,v))) ∈
      event R (add_nonneg hs zero_le_one) x G A δ := by
  have h := fun t : Wiener.Time (S+1) =>
    whole_margin R x u w v hs hd.le hd' hn hu hc hx hw hl hl' hv t.property
  apply strong_event _ _ _ _ hd
  refine ⟨fun t => ?_,fun t i => ?_,fun i => ?_,fun j => ?_⟩
  · rw [state_centered]
    exact (h t).1
  · rw [state_centered]
    exact (h t).2 i
  · have hh := hv 1 (right_mem_Icc.mpr zero_le_one) (.inl i)
    rw [one_mul,show R (.inl i) l = _ from congrFun hl i] at hh
    change |uses R v 1 (.inl i) - -(pos u i + uses R w S (.inl i))| ≤ δ/4 at hh
    change |pos u i + R (.inl i) (splice S.toNNReal (w,v) (S+1).toNNReal -
      splice S.toNNReal (w,v) 0)| ≤ δ/2
    rw [splice_last w v hs zero_le_one,map_add]
    unfold uses at hh
    rw [abs_le]
    constructor <;> linarith [(abs_le.mp hh).1,(abs_le.mp hh).2]
  · let t := Wiener.lastTime (add_nonneg hs zero_le_one)
    change state R x u (centered (S+1) (splice S.toNNReal (w,v))) t (.inr j) ≤ δ/2
    rw [state_centered]
    have hh := suffix_free R x u w v hs hd.le hd' hu hw hl' hv
      (right_mem_Icc.mpr zero_le_one) j
    rw [sub_self,zero_mul,zero_add] at hh
    exact hh.trans (by linarith)

end RenewableSelfRevision.Join

import RenewableSelfRevision.NonlinearBlock.Spliced

/-! Payment with a fixed normalized margin. There is deliberately no
assumption that a permissible history refills the stores. -/
noncomputable section
namespace RenewableSelfRevision.NonlinearBlock
open Markov Wiener Nonlinear Set Filter Topology MeasureTheory
open scoped NNReal Classical RealInnerProductSpace
variable {κ ι S A E V : Type*} [Fintype κ] [Fintype ι] [Fintype S] [Fintype A]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (Q : Law S A) (o : S) (Y : S → A → E) (X : E →L[ℝ] (κ → ℝ))
  {b : (κ → ℝ) → (κ → ℝ)} {K : ℝ≥0} {G : Set (κ → ℝ)}
  {T B γ d ε : ℝ} {w : List A} {x : κ → ℝ} {i : S}

variable (R : Book S A κ)
def inside (G : Set (κ → ℝ)) (B d : ℝ) (i : S) (x : κ → ℝ) (w : List A) :=
  ∀ y ∈ visits Q R B i x w, (fun j => y j+d) ∈ G

theorem inner (hb : LipschitzWith K b) (hg : Joint.Geometry G γ)
    (hR : Tracks Q o Y X R b) (ht : 0 < T) (hd : 0 < d) :
    ∀ᶠ B in atTop, ∀ i w, w.length = Law.horizon T B →
      Q.scaledPath (Q.correct o Y) i T B w ∈ returning X b G ht.le d →
      ∀ x, small d x →
        inside Q R G B (d/2) i x w ∧ small d (last Q R B i x w) := by
  obtain ⟨e,he,h⟩ := matching Q o Y X R hb hR ht (M:=1) zero_le_one
  filter_upwards [h,he.eventually_lt_const (half_pos hd)] with B hB heB i w hw ha x hx
  let v := flow b x (target Q o Y X T B i w)
  have hl : loopAt b G ht.le d d (d/2) (target Q o Y X T B i w) := interior_subset ha
  obtain ⟨h1,h2⟩ := hl x hx
  have hn : ∀ t, ‖v t‖ ≤ 1 := by
    intro t
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j => ?_
    have h3 := hg.cap _ (h1 t) j
    rw [Real.norm_eq_abs,abs_of_nonneg (flow_nonneg x _ hb t j)]
    exact (le_add_of_nonneg_right hd.le).trans h3
  obtain ⟨hv,_,hf⟩ := hB.2 i w hw x hx.1 (Or.inr hn)
  constructor
  · intro y hy
    obtain ⟨t,ht'⟩ := hv _ hy
    apply hg.down _ (h1 t)
    · exact fun j => add_nonneg (visits_nn Q R B i hx.1 w y hy j) (half_pos hd).le
    · intro j
      have hh := (abs_le.mp (Nonlinear.coord ht'.le j)).2
      linarith
  · refine ⟨final_nn Q R B i hx.1 w,fun j => ?_⟩
    have hh := (abs_le.mp (Nonlinear.coord hf.le j)).2
    linarith [h2 j]

omit [Fintype κ] [Fintype S] in
theorem inside_join (B d : ℝ) (i : S) (x : κ → ℝ) (u v : List A) :
    inside Q R G B d i x (u++v) ↔ inside Q R G B d i x u ∧
      inside Q R G B d (Q.last i u) (last Q R B i x u) v := by
  rw [inside,visits_join]
  simp only [inside,mem_union,or_imp,forall_and]

omit [Fintype κ] [Fintype S] in
theorem inside_prefix (n : ℕ) (h : inside Q R G B d i x w) :
    inside Q R G B d i x (w.take n) :=
  ((inside_join Q R (G:=G) B d i x (w.take n) (w.drop n)).mp (by rwa [List.take_append_drop])).1

end RenewableSelfRevision.NonlinearBlock

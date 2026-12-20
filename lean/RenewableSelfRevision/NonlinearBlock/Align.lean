import RenewableSelfRevision.NonlinearBlock.Motion

/-! A vanishing modulus, independent of start, mode and word, on each
fixed time window. We only need one bounded member of the compared pair. -/
noncomputable section
namespace RenewableSelfRevision.NonlinearBlock
open Markov Markov.Law Wiener Nonlinear Set Filter Topology MeasureTheory
open scoped NNReal Classical RealInnerProductSpace
variable {κ ι S A E V : Type*} [Fintype κ] [Fintype ι] [Fintype S] [Fintype A]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (Q : Law S A) (o : S) (Y : S → A → E) (X : E →L[ℝ] (κ → ℝ))
  {b : (κ → ℝ) → (κ → ℝ)} {K : ℝ≥0} {G : Set (κ → ℝ)}
  {T B γ d ε : ℝ} {w : List A} {x : κ → ℝ} {i : S}

theorem diagonal {P : ℝ → ℝ → Prop}
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ B in atTop, P B ε) :
    ∃ d : ℝ → ℝ, Tendsto d atTop (𝓝 0) ∧ ∀ᶠ B in atTop, 0 < d B ∧ P B (d B) := by
  let D := fun B => {ε : ℝ | 0 < ε ∧ P B ε}
  have hb (B : ℝ) : BddBelow (D B) := ⟨0,fun _ he => he.1.le⟩
  have he (B : ℝ) : ∃ ε : ℝ, 0 < B ∧ P B 1 → ε ∈ D B ∧ ε < sInf (D B)+1/B := by
    by_cases hh : 0 < B ∧ P B 1
    · obtain ⟨ε,hε,hu⟩ := exists_lt_of_csInf_lt (s:=D B) ⟨1,one_pos,hh.2⟩
        (lt_add_of_pos_right _ (one_div_pos.mpr hh.1))
      exact ⟨ε,fun _ => ⟨hε,hu⟩⟩
    exact ⟨0,fun h => (hh h).elim⟩
  choose d hd using he
  have ha := (eventually_gt_atTop (0:ℝ)).and (h 1 one_pos)
  refine ⟨d,tendsto_order.mpr ⟨?_,?_⟩,ha.mono fun B hB => (hd B hB).1⟩
  · intro a ha'
    exact ha.mono fun B hB => ha'.trans (hd B hB).1.1
  intro b hb'
  have hp := half_pos hb'
  filter_upwards [ha,h _ hp,(tendsto_id.const_div_atTop 1).eventually_lt_const hp] with B hB hP hl
  have hu := csInf_le (hb B) (show b/2 ∈ D B from ⟨hp,hP⟩)
  exact (hd B hB).2.trans (by change 1/B < b/2 at hl; linarith)

variable (R : Book S A κ)
def Close (B : ℝ) (i : S) (x : κ → ℝ) (w : List A) (v : Path κ T)
    (ht : 0 ≤ T) (ε : ℝ) :=
  (∀ p ∈ visits Q R B i x w, ∃ t, dist p (v t) < ε) ∧
  (∀ t, ∃ p ∈ visits Q R B i x w, dist p (v t) < ε) ∧
  dist (last Q R B i x w) (v (lastTime ht)) < ε

def Approximation (b : (κ → ℝ) → (κ → ℝ)) (T : ℝ) (ht : 0 ≤ T) (B ε M : ℝ) :=
  ∀ i w, w.length = horizon T B → ∀ x, 0 ≤ x →
    let v := flow b x (target Q o Y X T B i w)
    ((∀ p ∈ visits Q R B i x w, ‖p‖ ≤ M) ∨ ∀ t, ‖v t‖ ≤ M) →
      Close Q R B i x w v ht ε

theorem matching (hb : LipschitzWith K b) (hR : Tracks Q o Y X R b)
    (ht : 0 < T) {M : ℝ} (hM : 0 ≤ M) :
    ∃ d : ℝ → ℝ, Tendsto d atTop (𝓝 0) ∧
      ∀ᶠ B in atTop, 0 < d B ∧ Approximation Q o Y X R b T ht.le B (d B) M := by
  refine diagonal (P:=fun B d => Approximation Q o Y X R b T ht.le B d M) ?_
  intro ε he
  let e := min ε 1
  have he' : 0 < e := lt_min he one_pos
  obtain ⟨d,hd,hc⟩ := ((show ∀ᶠ d : ℝ in 𝓝[>] (0:ℝ), 0 < d from self_mem_nhdsWithin).and
    (eventually_nhdsWithin_of_eventually_nhds
      ((continuous_const.mul continuous_id).tendsto (0:ℝ) |>.eventually_lt_const
        (show localCost K b T M*0 < e by simpa)))).exists
  filter_upwards [hR T ht d hd] with B hB i u hu x hx v hv
  obtain ⟨n,t,q,z,y,Δ,⟨h0,h1,hy⟩,hE,hW⟩ := hB i u hu x hx
  have hu' : (∀ j ≤ n, ‖y j‖ ≤ M) ∨ ∀ s, ‖flow b (y 0) (target Q o Y X T B i u) s‖ ≤ M := by
    rw [h0]
    exact hv.imp_left (fun h j hj => h _ ((hy _).mpr ⟨j,hj,rfl⟩))
  obtain ⟨hL,hU,hF⟩ := matched_of_slow hb hM hE hW hc (min_le_right ..) hu'
  rw [h0] at hL hU hF
  have hl : e ≤ ε := min_le_left ..
  refine ⟨?_,?_,?_⟩
  · intro p hp
    obtain ⟨j,hj,rfl⟩ := (hy p).mp hp
    exact ⟨t j,(hL j hj).trans_le hl⟩
  · intro s
    obtain ⟨j,hj,h⟩ := hU s
    exact ⟨_,(hy _).mpr ⟨j,hj,rfl⟩,h.trans_le hl⟩
  rw [← h1]
  exact (hF (lastTime ht.le) rfl).trans_le hl

end RenewableSelfRevision.NonlinearBlock

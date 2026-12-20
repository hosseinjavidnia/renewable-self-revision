import RenewableSelfRevision.NonlinearBlock.Book

/-! A whole-word path including any subtransactions. Every subtransaction
belongs to the current word and every last state is inherited. -/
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

variable (R : Book S A κ)
def target (T B : ℝ) (i : S) (w : List A) :=
  project X T (Q.scaledPath (Q.correct o Y) i T B w)

def Records (B : ℝ) (i : S) (x : κ → ℝ) (u : List A) (n : ℕ) (y : ℕ → κ → ℝ) :=
  y 0 = x ∧ y n = last Q R B i x u ∧
  ∀ p, p ∈ visits Q R B i x u ↔ ∃ j ≤ n, p = y j

def Tracks (b : (κ → ℝ) → (κ → ℝ)) :=
  ∀ T : ℝ, 0 < T → ∀ d : ℝ, 0 < d → ∀ᶠ B in atTop,
    ∀ i w, w.length = horizon T B → ∀ x, 0 ≤ x →
    ∃ n t q z y Δ, Records Q R B i x w n y ∧
      Euler n b t q z y ∧ Tracked Δ d (target Q o Y X T B i w) n t q z

omit [Fintype κ] [Fintype S] in
theorem direct_step {j : ℕ} (hj : j < w.length) :
    last Q (direct Y X b) B i x (w.take (j+1)) = 0 ⊔
    (last Q (direct Y X b) B i x (w.take j) +
      (readUse Q Y X i B w (j+1)-readUse Q Y X i B w j) +
        (1/B^2) • b (last Q (direct Y X b) B i x (w.take j))) := by
  simp only [readUse,partialSum,List.take_succ_eq_append_getElem hj,last_join,
    accumulated_append,accumulated,add_zero,map_add,smul_add,add_sub_cancel_left]
  rfl

theorem tracks_direct :
    Tracks Q o Y X (direct Y X b) b := by
  intro T ht d hd
  obtain ⟨C,_,hc⟩ := physical_tracked Q o Y X
  filter_upwards [eventually_ge_atTop (1:ℝ),(tendsto_id.const_div_atTop C).eventually_lt_const hd]
    with B hB h i w hw x hx
  let y := fun j => last Q (direct Y X b) B i x (w.take j)
  refine ⟨horizon T B,clock ht.le B,id,readUse Q Y X i B w,y,1/B^2,?_,?_,?_⟩
  · refine ⟨rfl,?_,?_⟩
    · simp [y,← hw]
    intro p
    rw [← hw]
    constructor
    · exact visit_direct Q Y X B i x w p
    · rintro ⟨j,_,rfl⟩
      exact visit_prefix .. 
  · apply physical_euler Q Y X ht.le (one_pos.trans_le hB) hx
    intro j hj
    exact direct_step Q Y X (by rwa [hw])
  · have hh := hc T ht.le B hB i w
    exact ⟨hh.nn,hh.time_le.trans h.le,hh.mesh,hh.end_le,
      fun j hj => (hh.drive j hj).trans h.le,fun r s hs => (hh.osc r s hs).trans h.le⟩

end RenewableSelfRevision.NonlinearBlock

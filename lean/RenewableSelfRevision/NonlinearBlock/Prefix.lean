import RenewableSelfRevision.NonlinearBlock.Inner
import RenewableSelfRevision.Lower.Combine

/-! No chosen return state is substituted between two consecutive
blocks. The mode and every balance are carried forward. The artificial
offset index is a singleton here since the projected mark is unrestricted. -/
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

open Lower Reserve Markov.Law
variable (R : Book S A κ)
  (L : ι → S → A → List ℝ) (P : E →L[ℝ] V)
  (W : Set C(Wiener.Time T,E))
  {F : ℝ → ℝ → S → List A → Prop} {p : S → List A → ℝ}
  {base D₀ K₀ r c : ℝ}

def usable (G : Set (κ → ℝ)) (B d : ℝ) (i : S) (w : List A) :=
  ∀ x, small d x → inside Q R G B (d/2) i x w ∧ small d (last Q R B i x w)

def witnesses (G : Set (κ → ℝ)) (B d : ℝ) :=
  ∀ i w, w.length = horizon T B → Q.scaledPath (Q.correct o Y) i T B w ∈ W →
    usable Q R G B d i w

def sufficient (G : Set (κ → ℝ)) (F : ℝ → ℝ → S → List A → Prop) (B d : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∀ i w, Q.admissible i w →
    ‖P (Q.accumulated Y i w)‖ ≤ w.length*ε →
    (∀ j, funded B B (Q.book (L j) i w)) →
    inside Q R G B d i 0 w → F B ε i w

def lift (W : Set C(Wiener.Time T,E)) := (fun p : Unit × C(Wiener.Time T,E) => p.2) ⁻¹' W

def trivialUpdate (T : ℝ) (_ : Unit) (_ : C(Wiener.Time T,E)) := ()

omit [Fintype κ] [Fintype ι] in
theorem combine (hw : witnesses Q o Y R W G B d)
    {k : ℕ} {s : S × Unit} (ha : Lower.Route Q (Q.correct o Y) L
      (lift W) (trivialUpdate T) B k s w) (hk : 0 < k) : usable Q R G B d s.1 w := by
  induction ha with
  | done => exact (lt_irrefl _ hk).elim
  | @join k s v u _ hq hrest ih =>
    have hv := hw s.1 v.val ((mem_histories ..).mp v.property) hq.2
    intro x hx
    obtain ⟨hl,he⟩ := hv _ hx
    by_cases h : k = 0
    · subst k
      have hh : u = [] := by
        have hu := hrest.length Q _ L _ _ _
        exact List.length_eq_zero_iff.mp (by simpa using hu)
      rw [hh,List.append_nil]
      exact ⟨hl,he⟩
    obtain ⟨hl',he'⟩ := ih (Nat.pos_of_ne_zero h) _ he
    rw [inside_join,last_join]
    exact ⟨⟨hl,hl'⟩,he'⟩

end RenewableSelfRevision.NonlinearBlock

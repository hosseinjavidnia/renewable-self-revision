import RenewableSelfRevision.Verified.Population.Bound

/-! Local updates determine the entire event forest by recursion on addresses.
A missing individual stays missing. The auxiliary clock attached to such
vertices supplies bounds only, and is never counted as a real jump. -/
noncomputable section
namespace Population
open ProbabilityTheory MeasureTheory Filter Set Topology Real

structure Model (S : Type) where
  rate : S → ℝ
  ceiling : ℝ
  next : S → ℝ → Bool → Option S
  positive : 0 < ceiling
  bounded : ∀ s, rate s ∈ Ioc 0 ceiling

namespace Model
variable {S : Type} (P : Model S)

def intensity : Option S → ℝ
  | none => P.ceiling
  | some s => P.rate s

def update : Option S → Tree → Bool → Option S
  | none, _, _ => none
  | some s, w, b => P.next s (root w).2 b

def wait (s : Option S) (w : Tree) := clock (root w) / P.intensity s

def state (s : Option S) (w : Tree) : Node → Option S
  | [] => s
  | b::i => state (P.update s w b) (sub b w) i

def stamp (s : Option S) (w : Tree) : Node → ℝ
  | [] => 0
  | b::i => P.wait s w + stamp (P.update s w b) (sub b w) i

def below (w : Tree) (i : Node) : Tree := fun j => w (i++j)

def finish (s : Option S) (w : Tree) (i : Node) :=
  P.stamp s w i + P.wait (P.state s w i) (below w i)

/-- The vertices whose clock has started, and the vertices whose clock has rung. -/
def started (s : Option S) (w : Tree) (T : ℝ) :=
  {i : Node | P.state s w i ≠ none ∧ P.stamp s w i ≤ T}

def completed (s : Option S) (w : Tree) (T : ℝ) :=
  {i : Node | P.state s w i ≠ none ∧ P.finish s w i ≤ T}

def occupied (s : Option S) (w : Tree) (T : ℝ) :=
  {i : Node | i ∈ P.started s w T ∧ T < P.finish s w i}

theorem dead (w : Tree) (i : Node) : P.state none w i = none := by
  induction i generalizing w with
  | nil => rfl
  | cons _ _ ih => exact ih _

theorem limits (s : Option S) : P.intensity s ∈ Ioc 0 P.ceiling := by
  cases s with
  | none => exact ⟨P.positive,le_rfl⟩
  | some s => exact P.bounded s

theorem nn (s : Option S) (w : Tree) : 0 ≤ P.wait s w :=
  div_nonneg (le_max_right _ _) (P.limits s).1.le

theorem transitions (s : Option S) (w : Tree) (i : Node) (b : Bool) :
    P.state s w (i++[b]) = P.update (P.state s w i) (below w i) b ∧
    P.stamp s w (i++[b]) = P.finish s w i := by
  induction i generalizing s w with
  | nil => simp [state,stamp,finish,show below w [] = w by rfl]
  | cons a i ih =>
    have h := ih (P.update s w a) (sub a w)
    change _ = _ ∧ _ = _ at h
    simp only [List.cons_append,state,stamp,h.1,h.2,finish,add_assoc]
    exact ⟨rfl,rfl⟩

theorem comparison (s : Option S) (w : Tree) (i : Node) :
    elapsed w i ≤ P.ceiling * P.stamp s w i := by
  induction i generalizing w s with
  | nil => simp [elapsed,stamp]
  | cons b i ih =>
    rw [elapsed,stamp,mul_add]
    refine add_le_add ?_ (ih _ _)
    have h := mul_le_mul_of_nonneg_right (P.limits s).2 (P.nn s w)
    rw [wait,mul_div_cancel₀ _ (P.limits s).1.ne'] at h
    exact h

theorem depth (s : Option S) (T : ℝ) (n : ℕ) :
    law.real {w | ∃ i ∈ P.started s w T, n ≤ i.length} ≤
      exp (3*(P.ceiling*T)) * (1/2:ℝ)^n := by
  refine le_trans (measureReal_mono ?_) (early n _)
  rintro w ⟨i,hi,hn⟩
  exact ⟨i,hn,(P.comparison s w i).trans (mul_le_mul_of_nonneg_left hi.2 P.positive.le)⟩

def good (w : Tree) : Prop := ∀ (s : Option S) (T : ℝ),
    (P.started s w T).Finite ∧ (P.completed s w T).Finite ∧ (P.occupied s w T).Finite

theorem nonexplosive : ∀ᵐ w ∂law, P.good w := by
  filter_upwards [locally_finite] with w hw
  intro s T
  have h : (P.started s w T).Finite :=
    (hw (P.ceiling*T)).subset fun i hi =>
      (P.comparison s w i).trans (mul_le_mul_of_nonneg_left hi.2 P.positive.le)
  exact ⟨h,h.subset (fun _ hi => ⟨hi.1,(le_add_of_nonneg_right (P.nn _ _)).trans hi.2⟩),
    h.subset fun _ hi => hi.1⟩

theorem forward : ∀ᵐ w ∂law, ∀ (s : Option S) i, P.stamp s w i < P.finish s w i := by
  filter_upwards [clock_ae] with w hw
  intro s i
  apply lt_add_of_pos_right
  exact div_pos (by simpa [root,below] using hw i) (P.limits _).1

def deep (s : Option S) (w : Tree) := ∀ n : ℕ, ∃ i : Node, n ≤ i.length ∧ P.state s w i ≠ none

theorem present {s : Option S} {w : Tree} (h : P.deep s w) : s ≠ none := by
  rintro rfl
  obtain ⟨i,_,hi⟩ := h 0
  exact hi (P.dead w i)

theorem passes {s : Option S} {w : Tree} (i : Node) (hi : P.state s w i ≠ none)
    {T : ℝ} (ht : 0 ≤ T) (he : T < P.stamp s w i) :
    (P.occupied s w T).Nonempty := by
  induction i generalizing s w T with
  | nil => exact (not_lt_of_ge ht he).elim
  | cons b i ih =>
    by_cases h : T < P.wait s w
    · have h0 : s ≠ none := by
        rintro rfl
        exact hi (P.dead _ _)
      exact ⟨[],⟨h0,ht⟩,by simpa [finish,state,stamp,below] using h⟩
    rw [stamp] at he
    obtain ⟨j,⟨hj,hs⟩,hf⟩ := ih (s:=P.update s w b) (w:=sub b w) hi
      (sub_nonneg.mpr (not_lt.mp h)) (by linarith)
    refine ⟨b::j,⟨hj,?_⟩,?_⟩
    · rw [stamp]
      linarith
    · have h' : P.finish s w (b::j) =
          P.wait s w + P.finish (P.update s w b) (sub b w) j := by
        simp only [finish,stamp,state,add_assoc]
        rfl
      rw [h']
      linarith

theorem alive {s : Option S} {w : Tree} (hw : P.good w) (h : P.deep s w)
    (T : ℝ) (ht : 0 ≤ T) : (P.occupied s w T).Nonempty := by
  obtain ⟨n,hn⟩ := ((hw s T).1.image List.length).bddAbove
  obtain ⟨i,hi,hx⟩ := h (n+1)
  exact P.passes i hx ht (lt_of_not_ge (fun hh =>
    (Nat.not_succ_le_self n) (hi.trans (hn ⟨i,⟨hx,hh⟩,rfl⟩))))

end Model
end Population

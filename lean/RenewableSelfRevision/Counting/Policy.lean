import RenewableSelfRevision.Counting.Region

/-! A history-dependent attempt can be abandoned or infeasible. A miss
or departure from D ends the uninterrupted run. -/
noncomputable section
namespace RenewableSelfRevision.Counting.Control
open Finset
open scoped Classical
variable {S : Type} {A : Type*} [Fintype S] (K : S → A → S → ℝ)
  (legal : S → Set A) (D : Set S)
variable (σ : List S → S → Option A)

def chance : ℕ → List S → S → ℝ
  | 0, _, i => if i ∈ D then 1 else 0
  | n+1, w, i =>
    match σ w i with
    | none => 0
    | some a => if i ∈ D ∧ a ∈ legal i then
        ∑ j, K i a j * chance n (i::w) j else 0

variable {K legal D σ}
theorem at_most (h : Rows K legal) (n : ℕ) (w : List S) (i : S) :
    chance K legal D σ n w i ≤ 1 := by
  induction n generalizing w i with
  | zero => rw [chance]; split <;> simp
  | succ n ih =>
    rw [chance]
    split
    · exact zero_le_one
    rename_i a _
    split
    · rename_i ha
      exact le_trans (sum_le_sum (fun j _ =>
        mul_le_of_le_one_right (h.nn i a ha.2 j) (ih (i::w) j))) (h.cap i a ha.2)
    exact zero_le_one

theorem member (h : Rows K legal) {i : S} {a : A} (hi : i ∈ D)
    (ha : a ∈ legal i) (hs : ∑ j, K i a j = 1) (n : ℕ)
    (hp : ∀ j, 0 < K i a j → j ∈ region K legal D n) : i ∈ region K legal D (n+1) := by
  induction n with
  | zero =>
    exact ⟨hi,a,ha,(contained h ha).mpr ⟨hs,hp⟩⟩
  | succ n ih =>
    have hv (j) (hj : 0 < K i a j) : j ∈ region K legal D n :=
      decreasing K legal D (Nat.le_succ n) (hp j hj)
    exact ⟨ih hv,a,ha,(contained h ha).mpr ⟨hs,hp⟩⟩

theorem necessary (h : Rows K legal) {n : ℕ} {w : List S} {i : S}
    (hs : chance K legal D σ n w i = 1) : i ∈ region K legal D n := by
  induction n generalizing w i with
  | zero =>
    rw [chance] at hs
    split at hs
    · assumption
    · exact absurd hs zero_ne_one
  | succ n ih =>
    rw [chance] at hs
    split at hs
    · exact absurd hs zero_ne_one
    rename_i a _
    split at hs
    · rename_i ha
      have hu := h.nn i a ha.2
      have hv := at_most (D:=D) (σ:=σ) h n (i::w)
      have he := le_antisymm (h.cap i a ha.2) (hs.ge.trans (sum_le_sum
        (fun j _ => mul_le_of_le_one_right (hu j) (hv j))))
      exact member h ha.1 ha.2 he n fun j hj =>
        ih (supported_eq hu hv (hs.trans he.symm) j hj)
    exact absurd hs zero_ne_one

theorem stationary (h : Rows K legal) (D : Set S) :
    ∃ f : S → Option A, ∀ i ∈ viable K legal D, ∀ n w,
      chance K legal D (fun _ => f) n w i = 1 := by
  have good (i) (hi : i ∈ viable K legal D) :
      ∃ a ∈ legal i, inside K i a (viable K legal D) = 1 :=
    (show i ∈ shrink K legal (viable K legal D) by rwa [fixed]).2
  let f := fun i => if hi : i ∈ viable K legal D then some (good i hi).choose else none
  refine ⟨f,?_⟩
  intro i hi n w
  induction n generalizing w i with
  | zero => rw [chance,if_pos (admissible _ _ _ hi)]
  | succ n ih =>
    let a := (good i hi).choose
    have ha := (good i hi).choose_spec
    obtain ⟨he,hp⟩ := (contained h ha.1).mp ha.2
    have hf : f i = some a := dif_pos hi
    rw [chance,hf]
    have hia : i ∈ D ∧ a ∈ legal i := ⟨admissible _ _ _ hi,ha.1⟩
    simp only [if_pos hia]
    refine Eq.trans (sum_congr rfl ?_) he
    intro j _
    rcases (h.nn i a ha.1 j).eq_or_lt with hz | hj
    · rw [← hz, zero_mul]
    rw [ih j (hp j hj), mul_one]

theorem exact_region (h : Rows K legal) (D : Set S) (i : S) :
    i ∈ viable K legal D ↔
      ∃ policy, ∀ n, chance K legal D policy n [] i = 1 := by
  constructor
  · intro hi
    obtain ⟨f,hf⟩ := stationary h D
    exact ⟨fun _ => f,fun n => hf i hi n []⟩
  rintro ⟨σ',hσ⟩
  exact necessary h (hσ (Fintype.card S))

end RenewableSelfRevision.Counting.Control

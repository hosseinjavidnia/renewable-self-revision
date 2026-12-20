import RenewableSelfRevision.HistoricalBasal.Root

namespace RenewableSelfRevision.HistoricalBasal
open Set Relation
variable {S T : Type*}

def trial [Fintype S] (target : S → Bool) (edge : S → S → Bool) : ℕ → S → Bool
  | 0 => target
  | n+1 => fun x => trial target edge n x ||
      decide (∃ y,trial target edge n y ∧ edge x y)

def search [Fintype S] (target : S → Bool) (edge : S → S → Bool) :=
  trial target edge (Fintype.card S)

theorem correct [Fintype S] (target : S → Bool) (edge : S → S → Bool) (n : ℕ) (x : S) :
    trial target edge n x ↔ x ∈ layer {z|target z} {z|¬target z} (fun i j => edge i j) n := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    simp only [trial,Bool.or_eq_true,decide_eq_true_eq,ih,layer,mem_union,mem_setOf_eq]
    refine ⟨?_,fun h => h.imp_right And.right⟩
    rintro (h|h)
    · exact Or.inl h
    by_cases he : target x
    · exact Or.inl (layer_mono _ _ _ (Nat.zero_le n) he)
    exact Or.inr ⟨he,h⟩

theorem sound [Fintype S] (target : S → Bool) (edge : S → S → Bool) (x : S) :
    search target edge x ↔ ∃ k, RootPath {z|target z} {z|¬target z} (fun i j => edge i j) x k := by
  classical
  rw [search,correct]
  constructor
  · intro h
    obtain ⟨k,_,he⟩ := (recovered _ _ _ _ _).mp h
    exact ⟨k,he⟩
  · intro h
    have hh := (path_iff {z|target z} {z|¬target z} (fun i j => edge i j)
      (Set.disjoint_left.mpr fun _ hn hp => hn hp) x).mpr h
    exact layer_mono _ _ _ (Finset.card_le_univ _) hh

theorem relabel [Fintype S] [Fintype T] {t : S → Bool} {u : T → Bool}
    {e : S → S → Bool} {f : T → T → Bool} (σ : S ≃ T)
    (ht : ∀ x,t x = u (σ x)) (he : ∀ x y,e x y = f (σ x) (σ y)) (x : S) :
    search t e x = search u f (σ x) := by
  have hh (n : ℕ) (x : S) : trial t e n x = trial u f n (σ x) := by
    induction n generalizing x with
    | zero => exact ht _
    | succ n ih =>
      have hw : (∃ y, trial t e n y ∧ e x y) ↔ (∃ y, trial u f n y ∧ f (σ x) y) := by
        simp only [ih,he]
        exact (σ.surjective.exists (p := fun y => trial u f n y ∧ f (σ x) y)).symm
      simp only [trial,ih,he]
      exact congrArg (fun b => trial u f n (σ x) || b) (Bool.eq_iff_iff.mpr (by simpa [ih,he] using hw))
  rw [search,search,Fintype.card_congr σ,hh]

def route [Fintype S] [DecidableEq S] (E : S → S → Bool) (x y : S) :=
  search (fun z => decide (z=y)) E x

theorem route_iff [Fintype S] [DecidableEq S] (E : S → S → Bool) (x y : S) :
    route E x y ↔ ReflTransGen (fun i j => E i j) x y := by
  rw [route,sound]
  constructor
  · rintro ⟨k,h⟩
    induction h with
    | here _ ha =>
      simp only [mem_setOf_eq,decide_eq_true_eq] at ha
      rw [ha]
    | step _ _ _ _ he _ ih => exact ih.head he
  · intro h
    induction h using ReflTransGen.head_induction_on with
    | refl => exact ⟨0,.here _ (by simp)⟩
    | @head a b he _ ih =>
      by_cases h : a=y
      · exact ⟨0,.here _ (by simp [h])⟩
      obtain ⟨k,hk⟩ := ih
      exact ⟨k+1,.step a b _ (by simp [h]) he hk⟩

def feedback [Fintype S] [DecidableEq S] (E : S → S → Bool)
    (boundary work covers : S → Bool) : Bool :=
  decide (∃ x y,boundary x ∧ work y ∧ covers x ∧ x ≠ y ∧ route E x y ∧ route E y x)

theorem feedback_iff [Fintype S] [DecidableEq S] (E : S → S → Bool)
    (boundary work covers : S → Bool) :
    feedback E boundary work covers ↔
      ∃ x y,boundary x ∧ work y ∧ covers x ∧ x ≠ y ∧
        ReflTransGen (fun i j => E i j) x y ∧ ReflTransGen (fun i j => E i j) y x := by
  simp only [feedback,decide_eq_true_eq,route_iff]

/-- Every state may be its own augmented plant and provenance record.
The diagnostic bits B are accumulated only along one feasible history. -/
def append {B : Type*} [DecidableEq B] (paid : S → S → Bool)
    (tags : S → S → Finset B) (x y : S × Finset B) :=
  paid x.1 y.1 && decide (y.2=x.2 ∪ tags x.1 y.1)

theorem joined {B : Type*} [DecidableEq B] (paid : S → S → Bool)
    (tags : S → S → Finset B) (x y : S × Finset B) :
    append paid tags x y ↔ paid x.1 y.1 ∧ y.2=x.2 ∪ tags x.1 y.1 := by
  simp [append]

end RenewableSelfRevision.HistoricalBasal

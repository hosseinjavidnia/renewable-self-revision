import RenewableSelfRevision.Chamber.Positive

/-! Positive probability from exactly the positive physical transitions.
A successful route ends at the first qualifying arrival. -/
noncomputable section
namespace RenewableSelfRevision.Chamber
open scoped Classical
variable {I J O : Type}
open Finset Matrix Counting Predictor Renewal Filter Topology
open scoped Matrix.Norms.Operator
namespace Resolve
variable {X S U : Type} [Fintype X] [Fintype S] [Fintype U]
  (rates : X → U → ℝ) (dest : X → U → Option (X ⊕ S))
def route (x : X) (v : X ⊕ S) :=
  ∃ e, dest x e = some v ∧ 0 < rates x e

def via (x y : X) := route rates dest x (.inl y)

def allowed (x : X) : X ⊕ S → Prop
  | .inl y => Relation.ReflTransGen (via rates dest) x y
  | .inr z => ∃ y, Relation.ReflTransGen (via rates dest) x y ∧ route rates dest y (.inr z)

def gen := generator (live rates dest) (done rates dest)

variable {rates dest} (h : ∀ i e, 0 ≤ rates i e)
include h
omit [Fintype X] [Fintype S] in
theorem mass_pos {i : X} {v : X ⊕ S} :
    0 < mass rates dest i v ↔ route rates dest i v := by
  let f (e) := if dest i e = some v then rates i e else 0
  have hn : ∀ e, 0 ≤ f e := by intro e; unfold f; split <;> simp [h]
  have he : 0 < mass rates dest i v ↔ ∃ e, 0 < f e := by
    simpa [f,mass] using weighted_pos hn (fun _ => (zero_le_one : (0:ℝ) ≤ 1))
  rw [he,route]
  apply exists_congr
  intro e
  unfold f
  split <;> simp_all

omit [Fintype X] [Fintype S] in
theorem reach {x : X} {z : X ⊕ S} :
    follows (gen rates dest) (.inl x) z ↔ allowed rates dest x z := by
  constructor
  · intro hp
    induction hp with
    | refl => exact Relation.ReflTransGen.refl
    | @tail a b _ hu ih =>
      have hn : 0 < gen rates dest a b := hu
      cases a with
      | inr j => cases b <;> simp [gen,generator] at hn
      | inl i =>
        change Relation.ReflTransGen (via rates dest) x i at ih
        cases b with
        | inl j =>
          by_cases hij : i = j
          · subst j; exact ih
          have ht : 0 < mass rates dest i (.inl j) := by
            simpa [gen,generator,live,hij] using hn
          exact ih.tail ((mass_pos h).mp ht)
        | inr j => exact ⟨i,ih,(mass_pos h).mp hn⟩
  have hl (y : X) (hp : Relation.ReflTransGen (via rates dest) x y) :
      follows (gen rates dest) (.inl x) (.inl y) := by
    induction hp with
    | refl => exact .refl
    | @tail a b _ hu ih =>
      by_cases he : a = b
      · rwa [← he]
      have hp : 0 < mass rates dest a (.inl b) := (mass_pos h).mpr hu
      have hh : 0 < gen rates dest (.inl a) (.inl b) := by
        simpa [gen,generator,live,he] using hp
      exact Relation.ReflTransGen.tail ih hh
  cases z with
  | inl i => exact hl _
  | inr j =>
    rintro ⟨y,hp,ht⟩
    exact Relation.ReflTransGen.tail (hl y hp) ((mass_pos h).mpr ht)

theorem timing (x : X) (z : S) {t : ℝ} (ht : 0 < t) :
    0 < (∫ s in (0:ℝ)..t, flow (live rates dest) s * done rates dest) x z ↔
      ∃ y, Relation.ReflTransGen (via rates dest) x y ∧ route rates dest y (.inr z) := by
  rw [← first_return _ _ ht.le,upperRight_apply,flow_path _ _ _
    (well_formed rates dest h).killed ht]
  exact reach h

end Resolve
end RenewableSelfRevision.Chamber

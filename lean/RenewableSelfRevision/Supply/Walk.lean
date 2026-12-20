import RenewableSelfRevision.Supply.Design
import RenewableSelfRevision.Markov.History

/-! A walk remembers every resolved label, even when two outcomes land
at the same vertex. -/
noncomputable section
namespace RenewableSelfRevision.Supply
open Finset Matrix Relation Sparse Filter Topology
open scoped Classical
variable {X W : Type} {F : Next X W} {x y z : X} {v w : List W}

def go (F : Next X W) (x : X) (w : List W) := w.foldl (fun i a => (F i a).getD i) x

inductive Walk (F : Next X W) : X → List W → X → Prop
  | nil (x) : Walk F x [] x
  | cons {x y z a w} (he : F x a = some y) (h : Walk F y w z) : Walk F x (a::w) z

theorem Walk.last (h : Walk F x w y) : go F x w = y := by
  induction h with
  | nil => rfl
  | cons he _ ih => simpa [go,he] using ih

theorem Walk.append (h : Walk F x v y) (k : Walk F y w z) :
    Walk F x (v++w) z := by
  induction h with
  | nil => exact k
  | cons he _ ih => exact .cons he (ih k)

theorem Walk.split (h : Walk F x (v++w) z) :
    Walk F x v (go F x v) ∧ Walk F (go F x v) w z := by
  induction v generalizing x with
  | nil => exact ⟨.nil _,h⟩
  | cons a v ih =>
    cases h with
    | cons he h =>
      obtain ⟨hv,hw⟩ := ih h
      simpa only [go,List.foldl_cons,he,Option.getD_some] using And.intro (.cons he hv : Walk F _ _ _) hw

theorem Walk.reach (h : Walk F x w y) : arrive F x y := by
  induction h with
  | nil => exact .refl
  | cons he _ ih => exact ih.head ⟨_,he⟩

theorem walked (h : arrive F x y) : ∃ w, Walk F x w y := by
  induction h using ReflTransGen.head_induction_on with
  | refl => exact ⟨[],.nil _⟩
  | head h _ ih =>
    obtain ⟨a,ha⟩ := h
    obtain ⟨w,hw⟩ := ih
    exact ⟨a::w,.cons ha hw⟩

theorem Walk.repeat (h : Walk F x w x) (n : ℕ) :
    Walk F x (List.replicate n w).flatten x := by
  induction n with
  | zero => exact .nil _
  | succ n ih => rw [List.replicate_succ,List.flatten_cons]; exact h.append ih

theorem Walk.pump [Fintype X] (h : Walk F x w y) (hn : Fintype.card X ≤ w.length) :
    ∃ a b c z, w = a ++ b ++ c ∧ Walk F x a z ∧ Walk F z b z ∧ Walk F z c y ∧
      0 < b.length ∧ b.length ≤ Fintype.card X := by
  let f (i : Fin (Fintype.card X+1)) := go F x (w.take i.val)
  have hc : Fintype.card X < Fintype.card (Fin (Fintype.card X+1)) := by simp
  obtain ⟨i,j,hij,he⟩ := Fintype.exists_ne_map_eq_of_card_lt f hc
  wlog hm : i.val < j.val generalizing i j
  · exact this j i hij.symm he.symm (by omega)
  let a := w.take i.val
  let b := (w.drop i.val).take (j.val-i.val)
  let c := w.drop j.val
  have ha : a++b = w.take j.val := by
    conv_rhs => rw [← Nat.add_sub_of_le hm.le,List.take_add]
  have hw : w = a++b++c := by rw [ha]; exact (List.take_append_drop _ _).symm
  have hb : b.length = j.val-i.val := by simp [b]; omega
  have hh : Walk F x ((a++b)++c) y := hw ▸ h
  obtain ⟨hab,hc'⟩ := hh.split
  have eq : go F x (a++b) = go F x a := by rw [ha]; exact he.symm
  rw [eq] at hab hc'
  obtain ⟨h₁,h₂⟩ := hab.split
  exact ⟨a,b,c,_,hw,h₁,h₂,hc',by omega,by omega⟩

end RenewableSelfRevision.Supply

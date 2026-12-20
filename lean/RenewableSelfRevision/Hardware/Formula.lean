import RenewableSelfRevision.Hardware.Faces

namespace RenewableSelfRevision.Hardware.Faces

/-- Pre-routing cost counts forked input uses, constants, NOT, AND and
the four signed gates of OR. -/
inductive Formula (I : Type*) where
  | bit : I → Formula I
  | fixed : Bool → Formula I
  | neg : Formula I → Formula I
  | both : Formula I → Formula I → Formula I
  | any : Formula I → Formula I → Formula I

namespace Formula

variable {I : Type*}

def eval : Formula I → (I → Bool) → Bool
  | .bit i, x => x i
  | .fixed b, _ => b
  | .neg a, x => inv (a.eval x)
  | .both a b, x => gate (a.eval x) (b.eval x)
  | .any a b, x => either (a.eval x) (b.eval x)

def cost : Formula I → ℕ
  | .bit _ | .fixed _ => 1
  | .neg a => a.cost + 1
  | .both a b => a.cost+b.cost+1
  | .any a b => a.cost+b.cost+4

def matchWord (w : I → Bool) : List I → Formula I
  | [] => fixed true
  | i::l => both (if w i then bit i else neg (bit i)) (matchWord w l)

theorem at_spec (w x : I → Bool) (l : List I) :
    (matchWord w l).eval x = true ↔ ∀ i ∈ l, x i = w i := by
  induction l with
  | nil => simp [matchWord,eval]
  | cons i l ih =>
    cases h : w i <;> simp [matchWord,eval,h,ih]

theorem at_cost (w : I → Bool) (l : List I) : (matchWord w l).cost ≤ 3*l.length+1 := by
  induction l with
  | nil => simp [matchWord,cost]
  | cons i l ih =>
    cases h : w i <;> simp [matchWord,cost,h] <;> omega

def terms (ids : List I) : List (I → Bool) → Formula I
  | [] => fixed false
  | w::l => any (matchWord w ids) (terms ids l)

theorem terms_cost (ids : List I) (l : List (I → Bool)) :
    (terms ids l).cost ≤ (3*ids.length+5)*l.length+1 := by
  induction l with
  | nil => simp [terms,cost]
  | cons w l ih =>
    simp only [terms,cost,List.length_cons,Nat.mul_succ]
    have h := at_cost w ids
    omega

theorem terms_spec (ids : List I) (hi : ∀ i, i ∈ ids) (l : List (I → Bool)) (x : I → Bool) :
    (terms ids l).eval x = true ↔ x ∈ l := by
  induction l with
  | nil => simp [terms,eval]
  | cons w l ih =>
    simp only [terms,eval,either_eq,Bool.or_eq_true,at_spec,ih,List.mem_cons]
    have he : (∀ i ∈ ids, x i = w i) ↔ x = w :=
      ⟨fun h => funext fun i => h i (hi i),fun h _ _ => by rw [h]⟩
    rw [he]

open scoped Classical
noncomputable section

def all (I : Type*) [Fintype I] := (Finset.univ : Finset I).toList

def make [Fintype I] (f : (I → Bool) → Bool) :=
  terms (all I) ((all (I → Bool)).filter f)

theorem realize [Fintype I] (f : (I → Bool) → Bool) : (make f).eval = f := by
  ext x
  have h := terms_spec (all I) (by simp [all]) ((all (I → Bool)).filter f) x
  simpa [make,all] using h

theorem make_cost [Fintype I] (f : (I → Bool) → Bool) :
    (make f).cost ≤ (3*Fintype.card I+5)*2^Fintype.card I+1 := by
  have hh := terms_cost (all I) ((all (I → Bool)).filter f)
  refine hh.trans ?_
  have hi := List.length_filter_le f (all (I → Bool))
  simp only [all,Finset.length_toList,Finset.card_univ,Fintype.card_fun,Fintype.card_bool] at *
  gcongr

theorem bundle_cost [Fintype I] {O : Type*} [Fintype O] (f : (I → Bool) → O → Bool) :
    let b := Fintype.card I
    let c := Fintype.card O
    (∑ o, (make (fun x => f x o)).cost) ≤ 8*c*(b+1)*2^b+4*(b+c+1) := by
  dsimp only
  refine (Finset.sum_le_sum (s := Finset.univ) (fun o _ => make_cost (fun x => f x o))).trans ?_
  rw [Finset.sum_const,Finset.card_univ,smul_eq_mul]
  generalize Fintype.card I = b
  generalize Fintype.card O = c
  rw [Nat.mul_add,Nat.mul_one,←Nat.mul_assoc]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ (by nlinarith)) (by omega)

end
end Formula
end RenewableSelfRevision.Hardware.Faces

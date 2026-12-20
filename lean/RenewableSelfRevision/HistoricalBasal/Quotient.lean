import RenewableSelfRevision.HistoricalCore.H06Projection

noncomputable section
namespace RenewableSelfRevision.HistoricalBasal.Split
open Learning HistoricalCore.Lump
open scoped Classical
variable {S : Type} [Fintype S] (Q : Gen S) (P : Setoid S)

def advance : Setoid S where
  r x y := P x y ∧ ∀ f : S → ℝ,(∀ a b,P a b → f a = f b) → Q f x = Q f y
  iseqv := {
    refl := fun x => ⟨P.refl x,fun _ _ => rfl⟩
    symm := fun h => ⟨P.symm h.1,fun f hf => (h.2 f hf).symm⟩
    trans := fun h g => ⟨P.trans h.1 g.1,fun f hf => (h.2 f hf).trans (g.2 f hf)⟩ }

def tower : ℕ → Setoid S
  | 0 => P
  | k+1 => advance Q (tower k)

theorem split (x y : S) :
    advance Q P x y ↔ P x y ∧ ∀ b,
      lump Q (Quotient.mk P) x b = lump Q (Quotient.mk P) y b := by
  constructor
  · intro h
    refine ⟨h.1,fun b => ?_⟩
    rw [lump_eq,lump_eq]
    exact h.2 _ (fun u v he => by rw [Quotient.sound he])
  · rintro ⟨hp,hq⟩
    refine ⟨hp,fun f hf => ?_⟩
    let g : Quotient P → ℝ := Quotient.lift f hf
    change Q (g ∘ Quotient.mk P) x = Q (g ∘ Quotient.mk P) y
    rw [expand,expand]
    exact Finset.sum_congr rfl fun b _ => by rw [hq b]

def size (C : Setoid S) := Fintype.card (Quotient C)

theorem strict (hn : advance Q P ≠ P) : size P < size (advance Q P) := by
  let f : Quotient (advance Q P) → Quotient P := Quotient.map id (fun _ _ h => h.1)
  have hs : Function.Surjective f := by
    intro x
    induction x using Quotient.inductionOn with
    | _ x => exact ⟨Quotient.mk _ x,rfl⟩
  apply Fintype.card_lt_of_surjective_not_injective f hs
  intro hi
  apply hn
  ext x y
  exact ⟨fun h => h.1,fun h => Quotient.exact (hi (a₁:=Quotient.mk _ x)
    (a₂:=Quotient.mk _ y) (Quotient.sound h))⟩

theorem stops [Nonempty S] :
    advance Q (tower Q P (Fintype.card S-1)) = tower Q P (Fintype.card S-1) := by
  have hh (n : ℕ) (hn : advance Q (tower Q P n) ≠ tower Q P n) :
      n+1 < size (tower Q P (n+1)) := by
    induction n with
    | zero =>
      have hp : Nonempty (Quotient P) := ⟨Quotient.mk P (Classical.arbitrary S)⟩
      exact lt_of_le_of_lt (Fintype.card_pos (α:=Quotient P)) (strict Q P hn)
    | succ n ih =>
      apply lt_of_le_of_lt _ (strict Q _ hn)
      apply ih
      intro he
      apply hn
      rw [tower,he,he]
  by_contra hn
  have hl := hh _ hn
  have hu (C : Setoid S) : size C ≤ Fintype.card S :=
    Fintype.card_le_of_surjective (Quotient.mk C) Quotient.mk_surjective
  exact (not_lt_of_ge ((hu _).trans (by omega : Fintype.card S ≤ Fintype.card S-1+1))) hl

theorem coarsest (R : Setoid S) (hr : R ≤ P) (hs : advance Q R = R) (n : ℕ) :
    R ≤ tower Q P n := by
  induction n with
  | zero => exact hr
  | succ n ih =>
    intro x y he
    have hu : advance Q R x y := by rw [hs]; exact he
    exact ⟨ih he,fun f hf => hu.2 _ fun i j h => hf i j (ih h)⟩

theorem projects_quotient (hs : advance Q P = P) :
    ∃ R : Gen (Quotient P),projects Q R (Quotient.mk P) := by
  have he : ∀ x y, Quotient.mk P x = Quotient.mk P y → ∀ b,
      lump Q (Quotient.mk P) x b = lump Q (Quotient.mk P) y b := by
    intro x y hh
    exact ((split Q P x y).mp (by rw [hs]; exact Quotient.exact hh)).2
  obtain ⟨R,h,_⟩ := sufficient Q (Quotient.mk P) Quotient.mk_surjective he
  exact ⟨R,h⟩

theorem joint {X T : Type} [Fintype X] [Fintype T]
    {R : Gen T} {p : S → T} (hp : projects Q R p)
    (L : T → Gen X) (v : X × T → ℝ) (x : X) (z : S) :
    L (p z) (fun u => v (u,p z)) x + Q (fun w => v (x,p w)) z =
    L (p z) (fun u => v (u,p z)) x + R (fun w => v (x,w)) (p z) :=
  congrArg (_ + ·) (congrFun (hp (fun w => v (x,w))) z)

end RenewableSelfRevision.HistoricalBasal.Split

import RenewableSelfRevision.Hardware.Formula

namespace RenewableSelfRevision.Hardware.Faces

/-- Each constructor is a forward strip with only adjacent inputs. A track
is labelled by its value as a function of the *whole* initial word. The
depth, geometry and order are independent of that input. Each unit of depth
reserves enough local settling phases for any of the finite primitive tiles. -/
inductive Strip {X : Type*} : List (X → Bool) → List (X → Bool) → ℕ → Prop
  | hold (l) : Strip l l 0
  | extend (a : X → Bool) {l r n} : Strip l r n → Strip (a::l) (a::r) n
  | follow {l m r n j} : Strip l m n → Strip m r j → Strip l r (n+j)
  | cross (a b : X → Bool) (l) : Strip (a::b::l)
      ((fun x => (exchange (a x) (b x)).1)::(fun x => (exchange (a x) (b x)).2)::l) 1
  | duplicate (a : X → Bool) (l) : Strip (a::l)
      ((fun x => (fork (a x)).1)::(fun x => (fork (a x)).2)::l) 1
  | inhibit (a : X → Bool) (l) : Strip (a::l) ((fun x => inv (a x))::l) 1
  | and2 (a b : X → Bool) (l) : Strip (a::b::l) ((fun x => gate (a x) (b x))::l) 1
  | or2 (a b : X → Bool) (l) : Strip (a::b::l) ((fun x => either (a x) (b x))::l) 1
  | bias (b : Bool) (l) : Strip l ((fun _ => b)::l) 1

def reach {X : Type*} (l r : List (X → Bool)) := ∃ n, Strip l r n

namespace reach
variable {X : Type*} {l r m : List (X → Bool)}

theorem trans (h : reach l m) (g : reach m r) : reach l r := by
  obtain ⟨_,h⟩ := h
  obtain ⟨_,g⟩ := g
  exact ⟨_,h.follow g⟩

theorem cons (h : reach l r) (a : X → Bool) : reach (a::l) (a::r) := by
  obtain ⟨_,h⟩ := h
  exact ⟨_,h.extend a⟩

theorem permute (h : l.Perm r) : reach l r := by
  induction h with
  | nil => exact ⟨0,Strip.hold _⟩
  | cons a _ ih => exact ih.cons a
  | swap a b l => exact ⟨1,by simpa only [crossing] using Strip.cross b a l⟩
  | trans _ _ iu iv => exact iu.trans iv

theorem branch {a : X → Bool} (ha : a ∈ l) : reach l (a::l) := by
  classical
  have hp := List.perm_cons_erase ha
  have hd : reach (a::l.erase a) (a::a::l.erase a) :=
    ⟨1,by simpa only [fork_eq] using Strip.duplicate a (l.erase a)⟩
  exact (permute hp).trans (hd.trans ((permute hp.symm).cons _))

variable {I : Type*} {L : List ((I → Bool) → Bool)}

theorem compile (e : Formula I) (h : ∀ i, (fun x => x i) ∈ L) :
    reach L (e.eval::L) := by
  induction e with
  | bit i => exact branch (h i)
  | fixed b => exact ⟨1,Strip.bias b _⟩
  | neg a ih => exact ih.trans ⟨1,Strip.inhibit _ _⟩
  | both a b ih ig => exact ig.trans ((ih.cons _).trans ((permute (List.Perm.swap _ _ _)).trans
      ⟨1,Strip.and2 _ _ _⟩))
  | any a b ih ig => exact ig.trans ((ih.cons _).trans ((permute (List.Perm.swap _ _ _)).trans
      ⟨1,Strip.or2 _ _ _⟩))

open Formula
noncomputable section

def inputs (I : Type*) [Fintype I] := (all I).map (fun i (x : I → Bool) => x i)

theorem bundle [Fintype I] {O : Type*} (f : (I → Bool) → O → Bool) (os : List O) :
    reach (inputs I) (os.map (fun o x => f x o) ++ inputs I) := by
  induction os with
  | nil => exact ⟨0,Strip.hold _⟩
  | cons o os ih =>
    rw [List.map_cons,List.cons_append]
    refine ih.trans ?_
    have he := compile (make fun x => f x o)
      (L := os.map (fun o x => f x o) ++ inputs I) (by
        intro i
        exact List.mem_append_right _ (List.mem_map.mpr ⟨i,by simp [all],rfl⟩))
    rw [realize] at he
    exact he

theorem synthesize [Fintype I] {O : Type*} [Fintype O] (f : (I → Bool) → O → Bool) :
    ∃ n, Strip (inputs I) ((all O).map (fun o x => f x o) ++ inputs I) n :=
  bundle f _

end
end reach
end RenewableSelfRevision.Hardware.Faces

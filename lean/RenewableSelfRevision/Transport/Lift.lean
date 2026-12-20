import RenewableSelfRevision.Transport.Routes

/-! A finite deterministic cover with injective live steps on each fibre
is irreducible on its reachable lift, including periodic base chains. -/
set_option autoImplicit false
noncomputable section
namespace RenewableSelfRevision.Transport
open Markov Markov.Law Relation
open scoped Classical
variable {S A Z : Type*} [Fintype A]

structure Cover (Q : Law S A) (Z : Type*) where
  mode : Z → S
  step : Z → A → Z
  proj : ∀ z a, 0 < Q.p (mode z) a → mode (step z a) = Q.dest (mode z) a
  inj : ∀ z z' a, mode z = mode z' → 0 < Q.p (mode z) a →
    step z a = step z' a → z = z'

namespace Cover
variable {Q : Law S A} (C : Cover Q Z)

def go (z : Z) : List A → Z
  | [] => z
  | a::w => go (C.step z a) w

theorem go_append (x : Z) (v w : List A) : C.go x (v++w) = C.go (C.go x v) w := by
  induction v generalizing x with
  | nil => rfl
  | cons a v ih => exact ih _

theorem go_mode (z : Z) (w : List A) (h : Q.admissible (C.mode z) w) :
    C.mode (C.go z w) = Q.last (C.mode z) w := by
  induction w generalizing z with
  | nil => rfl
  | cons a w ih =>
    rw [admissible] at h
    rw [go,ih _ (by rw [C.proj _ _ h.1]; exact h.2),C.proj _ _ h.1,last]

theorem go_injective {x y : Z} {w : List A} (hm : C.mode x = C.mode y)
    (h : Q.admissible (C.mode x) w) (he : C.go x w = C.go y w) : x = y := by
  induction w generalizing x y with
  | nil => exact he
  | cons a w ih =>
    rw [admissible] at h
    refine C.inj x y a hm h.1 (ih ?_ ?_ he)
    · rw [C.proj _ _ h.1, C.proj _ _ (by rw [← hm]; exact h.1),hm]
    · rw [C.proj _ _ h.1]
      exact h.2

def path (x y : Z) : Prop :=
  ∃ w, Q.admissible (C.mode x) w ∧ C.go x w = y

theorem trivial_path (x : Z) : C.path x x := ⟨[],trivial,rfl⟩

theorem join {x y z : Z} (h : C.path x y) (k : C.path y z) : C.path x z := by
  obtain ⟨v,hv,rfl⟩ := h
  obtain ⟨w,hw,rfl⟩ := k
  exact ⟨v++w,by rw [admissible_append,← C.go_mode x v hv]; exact ⟨hv,hw⟩,C.go_append ..⟩

theorem hop (z : Z) (a : A) (h : 0 < Q.p (C.mode z) a) : C.path z (C.step z a) :=
  ⟨[a],⟨h,trivial⟩,rfl⟩

theorem reverse [Finite Z] {x y : Z} (h : C.path x y) : C.path y x := by
  obtain ⟨u,hu,he⟩ := Perron.reach_word Q (C.mode y) (C.mode x)
  obtain ⟨w,hw,hw'⟩ := C.join h (show C.path y (C.go y u) from ⟨u,hu,rfl⟩)
  have he' : C.mode (C.go x w) = C.mode x := by rw [hw',C.go_mode _ _ hu,he]
  have hxy : C.path y (C.go x w) := ⟨u,hu,hw'.symm⟩
  let T := {z : Z // C.mode z = C.mode x ∧ C.path y z}
  have hwz (z : T) : Q.admissible (C.mode z.val) w := by rw [z.property.1]; exact hw
  let f : T → T := fun z => ⟨C.go z.val w,by
    rw [C.go_mode _ _ (hwz z),z.property.1,← C.go_mode x w hw,he'],
    C.join z.property.2 ⟨w,hwz z,rfl⟩⟩
  have hf : Function.Injective f := by
    intro z z' h
    exact Subtype.ext (C.go_injective (z.property.1.trans z'.property.1.symm) (hwz z)
      (congrArg Subtype.val h))
  obtain ⟨z,hz⟩ := Finite.surjective_of_injective hf ⟨C.go x w,he',hxy⟩
  have heq : z.val = x := C.go_injective z.property.1 (hwz z) (congrArg Subtype.val hz)
  exact heq ▸ z.property.2

variable (o : Z)

abbrev Orbit := {z : Z // C.path o z}

def start : C.Orbit o := ⟨o,C.trivial_path o⟩

instance : Nonempty (C.Orbit o) := ⟨C.start o⟩

def dest (z : C.Orbit o) (a : A) : C.Orbit o :=
  if h : 0 < Q.p (C.mode z.val) a then
    ⟨C.step z.val a,C.join z.property (C.hop _ _ h)⟩
  else z

theorem dest_val (z : C.Orbit o) (a : A) (h : 0 < Q.p (C.mode z.val) a) :
    (C.dest o z a).val = C.step z.val a := by simp [dest,h]

def link (x y : C.Orbit o) : Prop :=
  ∃ a, 0 < Q.p (C.mode x.val) a ∧ C.dest o x a = y

theorem link_reach (x y : C.Orbit o) (h : C.path x.val y.val) :
    ReflTransGen (C.link o) x y := by
  obtain ⟨w,hw,he⟩ := h
  induction w generalizing x with
  | nil => exact (Subtype.ext (show x.val = y.val from he)) ▸ ReflTransGen.refl
  | cons a w ih =>
    rw [admissible] at hw
    refine ReflTransGen.head (show C.link o x (C.dest o x a) from ⟨a,hw.1,rfl⟩) (ih _ ?_ ?_)
    · rw [C.dest_val _ _ _ hw.1,C.proj _ _ hw.1]
      exact hw.2
    · rw [C.dest_val _ _ _ hw.1]
      exact he

variable [Finite Z]

def law : Law (C.Orbit o) A where
  dest := C.dest o
  p := fun z => Q.p (C.mode z.val)
  nn := fun z => Q.nn (C.mode z.val)
  total := fun z => Q.total (C.mode z.val)
  reach := fun x y => C.link_reach o x y (C.join (C.reverse x.property) y.property)

theorem projection (z : C.Orbit o) (a : A) (h : 0 < Q.p (C.mode z.val) a) :
    C.mode ((C.law o).dest z a).val = Q.dest (C.mode z.val) a := by
  change C.mode (C.dest o z a).val = _
  rw [C.dest_val _ _ _ h,C.proj _ _ h]

theorem weight (z : C.Orbit o) (w : List A) :
    Q.weightPath (C.mode z.val) w = (C.law o).weightPath z w := by
  induction w generalizing z with
  | nil => rfl
  | cons a w ih =>
    rw [weightPath,weightPath]
    change Q.p _ _ * _ = Q.p (C.mode z.val) a * _
    rcases (Q.nn (C.mode z.val) a).eq_or_lt with h|h
    · simp [← h]
    · rw [← C.projection o z a h,ih]

theorem admissible_iff (z : C.Orbit o) (w : List A) :
    Q.admissible (C.mode z.val) w ↔ (C.law o).admissible z w := by
  rw [← weightPath_pos,← weightPath_pos,C.weight]

end Cover
end RenewableSelfRevision.Transport

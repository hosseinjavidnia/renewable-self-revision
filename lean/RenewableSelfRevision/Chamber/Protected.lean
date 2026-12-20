import RenewableSelfRevision.Chamber.Ablation

/-! A continuation already starting with a spare cannot copy along a
path which uses no occupied-spare reaction. Test which channel set is
needed for the duty before and after the same paid replacement. -/
noncomputable section
namespace RenewableSelfRevision.Chamber
open scoped Classical
variable {I J O : Type}
variable {C : Capacity I J} {p : Price I J O} {s : Step I J O}
  {x y : State I J} {w : List (Step I J O)}

def requiresSpare (e : Event I J O) :=
  match e with
  | .reaction (.load _) | .reaction (.probe _ _) | .reaction (.loss _) |
    .reaction (.discard _) | .reaction (.promote _) => True
  | _ => False

theorem held_spare {i : I} (h : Enabled C p s) (hs : s.src.spare = some i)
    (hn : ¬ requiresSpare s.e) :
    ¬ uses s.e ∧ (out p s).spare = some i := by
  obtain ⟨z,c,e⟩ := s
  change z.spare = some i at hs
  change ¬ requiresSpare e at hn
  have ha := h.enabledFrom
  change enabled z e at ha
  cases e with
  | instruction => exact ⟨id,hs⟩
  | reaction v =>
    cases v <;> first | exact ⟨id,hs⟩ | exact (hn trivial).elim | skip
    simp [enabled,guard,hs] at ha

theorem protected_path {i : I} (h : Steps C p x w y) (hs : x.spare = some i)
    (hn : ∀ r ∈ w, ¬ requiresSpare r.e) :
    Steps C p (remove x) (w.map eraseSpare) (remove y) ∧
    ∀ r ∈ w, ¬ uses r.e := by
  suffices hh : ∀ r ∈ w, ¬ uses r.e from ⟨without_spare h hh,hh⟩
  induction h with
  | nil => simp
  | @cons r _ _ ok ht ih =>
    obtain ⟨hr,h'⟩ := held_spare ok hs (hn r List.mem_cons_self)
    exact List.forall_mem_cons.mpr ⟨hr,ih h' (fun s he => hn s (List.mem_cons_of_mem _ he))⟩

def sever (x : State I J) : State I J := {x with active := none}

def promote (p : Price I J O) (x : State I J) (c i : I) :=
  out p ⟨x,c,.reaction (.promote i)⟩

theorem severed (C : Capacity I J) (x : State I J) : ¬ Live C (sever x) := by
  simp [sever,Live]

theorem handoff {c i : I} (h : Enabled C p ⟨x,c,.reaction (.promote i)⟩) :
    x.active = some c ∧ x.spare = some i ∧ x.kit = true ∧
    (remove x).active = some c ∧ Live C (remove x) ∧ ¬ Live C (sever x) ∧
    let z := promote p x c i
    z.active = some i ∧ z.spare = none ∧ z.kit = false ∧ z.work + p.promote i = x.work ∧
      Live C z ∧ ¬ Live C (sever z) ∧ z.damage = x.damage := by
  refine ⟨h.token,h.enabledFrom.1,h.enabledFrom.2,h.token,h.live,severed _ _,rfl,rfl,rfl,
    ?_,⟨rfl,h.live.2⟩,severed _ _,rfl⟩
  exact Nat.sub_add_cancel h.funded

theorem impossible_after_sever {z : State I J} (h : Steps C p (sever x) w z) :
    w = [] ∧ ¬ Live C z := by
  obtain ⟨he,hz⟩ := no_post_failure h (severed _ _)
  exact ⟨he,hz ▸ severed _ _⟩

end RenewableSelfRevision.Chamber

import RenewableSelfRevision.Chamber.Owner

/-! Literal spare deletion changes the empty-slot build guard. Preserve
support along incumbent transitions, without equating path weights. -/
noncomputable section
namespace RenewableSelfRevision.Chamber
open scoped Classical
variable {I J O : Type}
variable {C : Capacity I J} {p : Price I J O} {s : Step I J O}
  {x y : State I J} {w : List (Step I J O)}

def remove (z : State I J) : State I J := {z with spare := none}

def eraseSpare (r : Step I J O) := {r with src := remove r.src}

def uses (e : Event I J O) :=
  match e with
  | .reaction (.copy _) | .reaction (.load _) | .reaction (.probe _ _) | .reaction (.loss _) |
    .reaction (.discard _) | .reaction (.promote _) => True
  | _ => False

theorem mirrored (h : Enabled C p s) (hn : ¬ uses s.e) :
    Enabled C p (eraseSpare s) ∧ out p (eraseSpare s) = remove (out p s) := by
  obtain ⟨z,c,e⟩ := s
  change ¬ uses e at hn
  have ha := h.enabledFrom
  change enabled z e at ha
  have he : out p (eraseSpare ⟨z,c,e⟩) = remove (out p ⟨z,c,e⟩) := by
    cases e with
    | instruction => rfl
    | reaction l =>
      cases l <;> first | rfl | exact (hn trivial).elim
  have hg : enabled (remove z) e := by
    cases e with
    | instruction => trivial
    | reaction l =>
      cases l <;> first | exact ha | exact (hn trivial).elim
  refine ⟨⟨h.initial,h.live,h.token,hg,h.funded,?_⟩,he⟩
  rw [he]
  exact h.fit

theorem without_spare (h : Steps C p x w y) (hn : ∀ r ∈ w, ¬ uses r.e) :
    Steps C p (remove x) (w.map eraseSpare) (remove y) := by
  induction h with
  | nil => exact .nil _
  | @cons r _ _ ok _ ih =>
    obtain ⟨ha,he⟩ := mirrored ok (hn r List.mem_cons_self)
    apply Steps.cons ha
    rw [he]
    exact ih fun _ h' => hn _ (List.mem_cons_of_mem _ h')

theorem mirrored_hazard {c : I} (r : Rates I J) (q : I → I → ℝ) (u : Command)
    {l : Label I J} (h : Enabled C p ⟨x,c,.reaction l⟩)
    (hn : ¬ uses (O:=O) (.reaction l)) :
    hazard C p q r u (remove x) l = hazard C p q r u x l := by
  rw [enabled_rate q r u c h,enabled_rate q r u c (mirrored h hn).1]

theorem copy_freed {c i j : I} (hx : Bounded C x) (hl : Live C x)
    (ha : x.active = some c) (hs : x.spare = some j) (hk : x.kit = true)
    (hw : p.build c ≤ x.work) (q : I → I → ℝ) (r : Rates I J) :
    hazard C p q r .build x (.copy i) = 0 ∧
    hazard C p q r .build (remove x) (.copy i) = r.build c * q c i := by
  constructor
  · have hn : ¬ Enabled C p ⟨x,c,.reaction (.copy i)⟩ := by
      rw [copy_iff hx hl ha]
      simp [hs]
    simp [hazard,ha,hn]
  have hm := (copy_iff (x:=remove x) (C:=C) (p:=p) (c:=c) (i:=i) hx hl ha).mpr ⟨rfl,hk,hw⟩
  rw [enabled_rate q r _ c hm]
  simp [rate]

end RenewableSelfRevision.Chamber

import RenewableSelfRevision.Markov.Inner
import RenewableSelfRevision.Coefficient.Chord
import RenewableSelfRevision.Coefficient.Return

/-! Compact artificial offsets and an open returning event. On each
admitted word the update records the actual endpoint, with no reset. -/
noncomputable section
namespace RenewableSelfRevision.Join
open Markov.Law Coefficient
open scoped Classical InnerProductSpace
variable {ι I F E V : Type*} [Fintype I] [Fintype F] [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (R : I ⊕ F → E →L[ℝ] ℝ) (L : (ι → ℝ) →L[ℝ] E) (J : E →L[ℝ] V)
  (A : Submodule ℝ (I → ℝ)) {T δ : ℝ} (ht : 0 ≤ T)

def forced : E →L[ℝ] (I → ℝ) := ContinuousLinearMap.pi (fun i => R (.inl i))
def free : E →L[ℝ] (F → ℝ) := ContinuousLinearMap.pi (fun j => R (.inr j))
def offsets := LinearMap.range ((forced R).comp L).toLinearMap

def Closing : Prop :=
  ∃ C : ℝ, ∀ η ∈ offsets R L, ‖η‖ ≤ 2 → ∀ z : V,
    ∃ v : ι → ℝ, forced R (L v) = η ∧ (∀ j, R (.inr j) (L v) < -3) ∧ ‖v‖ ≤ C ∧
      ∀ u, ‖u - J (L v)‖ ≤ 1/2 → ‖z‖/2 ≤ ⟪z,u⟫_ℝ

def states (F : Type*) (δ : ℝ) :=
  (Set.Icc (fun _ : I => -δ) (fun _ => δ) ∩ (A : Set (I → ℝ))) ×ˢ
    Set.Icc (0 : F → ℝ) (fun _ => δ)

abbrev Offset (F : Type*) (δ : ℝ) := ↥(states A F δ)

instance compactOffset : CompactSpace (Offset A F δ) :=
  isCompact_iff_compactSpace.mp
    ((isCompact_Icc.inter_right A.closed_of_finiteDimensional).prod isCompact_Icc)

variable {A}
def origin (hd : 0 ≤ δ) : Offset A F δ :=
  ⟨(0,0),⟨⟨fun _ => neg_nonpos.mpr hd,fun _ => hd⟩,A.zero_mem⟩,le_rfl,fun _ => hd⟩

def pos (u : Offset A F δ) := u.val.1
def slack (u : Offset A F δ) := u.val.2

omit [Fintype I] [Fintype F] in
@[fun_prop] theorem pos_continuous : Continuous (pos (A:=A) (F:=F) (δ:=δ)) :=
  continuous_fst.comp continuous_subtype_val

omit [Fintype I] [Fintype F] in
@[fun_prop] theorem slack_continuous : Continuous (slack (A:=A) (F:=F) (δ:=δ)) :=
  continuous_snd.comp continuous_subtype_val

variable (x : I → ℝ) (G : Set (I ⊕ F → ℝ))
def start (u : Offset A F δ) : I ⊕ F → ℝ
  | .inl i => x i + 4*δ + pos u i
  | .inr j => slack u j

def freePath (u : Offset A F δ) (w : C(Time T,E)) (t : Time T) :=
  Wiener.reflectionAt (slack u) (Wiener.project (free R) T w) t

def state (u : Offset A F δ) (w : C(Time T,E)) (t : Time T) : I ⊕ F → ℝ
  | .inl i => start x u (.inl i) + R (.inl i) (w t)
  | .inr j => freePath R u w t j

def raw (u : Offset A F δ) (w : C(Time T,E)) :=
  (pos u + forced R (w (Wiener.lastTime ht)),freePath R u w (Wiener.lastTime ht))

def update (u : Offset A F δ) (w : C(Time T,E)) : Offset A F δ :=
  if h : raw R ht u w ∈ states A F δ then ⟨raw R ht u w,h⟩ else u

def safe (u : Offset A F δ) (w : C(Time T,E)) : Prop :=
  (∀ t, WithinMargin G (8*δ) (state R x u w t)) ∧
  (∀ t i, δ ≤ state R x u w t (.inl i)) ∧
  (∀ i, |(raw R ht u w).1 i| ≤ δ) ∧ (∀ j, (raw R ht u w).2 j ≤ δ)

def event (A : Submodule ℝ (I → ℝ)) (δ : ℝ) :=
  interior {p : Offset A F δ × C(Time T,E) | safe R ht x G p.1 p.2}

omit [Fintype I] in
theorem event_open (A : Submodule ℝ (I → ℝ)) (δ : ℝ) :
    IsOpen (event R ht x G A δ) := isOpen_interior

omit [Fintype I] [Fintype F] in
theorem pos_bounds (u : Offset A F δ) (i : I) : |pos u i| ≤ δ :=
  abs_le.mpr ⟨u.property.1.1.1 i,u.property.1.1.2 i⟩

omit [Fintype I] [Fintype F] in
theorem slack_bounds (u : Offset A F δ) (j : F) : 0 ≤ slack u j ∧ slack u j ≤ δ :=
  ⟨u.property.2.1 j,u.property.2.2 j⟩

omit [Fintype I] [Fintype F] in
theorem start_nn (hx : 0 ≤ x) (hd : 0 ≤ δ) (u : Offset A F δ) : 0 ≤ start x u := by
  rintro (i|j)
  · change 0 ≤ x i + 4*δ + pos u i
    linarith [(abs_le.mp (pos_bounds u i)).1,show 0 ≤ x i from hx i]
  · exact (slack_bounds u j).1

omit [Fintype I] in
theorem free_nn (u : Offset A F δ) (w : C(Time T,E)) (t : Time T) (j : F) :
    0 ≤ freePath R u w t j :=
  reflected_nonneg (Wiener.prefix_bounded (Wiener.project (free R) T w) t j)
    ⟨⟨t,Set.mem_Iic.mpr (le_refl t)⟩,rfl⟩ _

omit [Fintype ι] [Fintype I] in
theorem update_eq {u : Offset (offsets R L) F δ} {w : C(Time T,E)}
    (h : safe R ht x G u w) (hs : w (Wiener.lastTime ht) ∈ LinearMap.range L.toLinearMap) :
    (update R ht u w).val = raw R ht u w := by
  have ha : forced R (w (Wiener.lastTime ht)) ∈ offsets R L := by
    obtain ⟨v,hv⟩ := hs
    exact ⟨v,congrArg (forced R) hv⟩
  have he : raw R ht u w ∈ states (offsets R L) F δ :=
    ⟨⟨⟨fun i => (abs_le.mp (h.2.2.1 i)).1,fun i => (abs_le.mp (h.2.2.1 i)).2⟩,
      (offsets R L).add_mem u.property.1.2 ha⟩,free_nn R u w _,h.2.2.2⟩
  rw [update,dif_pos he]

omit [Fintype ι] in
theorem valid (hd : 0 ≤ δ) {u : Offset (offsets R L) F δ} {w : C(Time T,E)}
    (he : (u,w) ∈ event R ht x G (offsets R L) δ)
    (hs : w (Wiener.lastTime ht) ∈ LinearMap.range L.toLinearMap) :
    pos (update R ht u w) = pos u + forced R (w (Wiener.lastTime ht)) ∧
    ∃ y : Time T → I ⊕ F → ℝ, envelope R w (start x u) y ∧
      (∀ t, WithinMargin G (8*δ) (y t)) ∧
      y (Wiener.lastTime ht) = start x (update R ht u w) := by
  unfold event at he
  have h := interior_subset he
  change safe R ht x G u w at h
  have hu := update_eq R L ht x G h hs
  refine ⟨congrArg Prod.fst hu,state R x u w,?_,h.1,?_⟩
  · intro t j
    cases j with
    | inr j => exact le_rfl
    | inl i =>
      have b := Wiener.prefix_bounded (Wiener.project (forced R) T w) t i
      apply (reflected_le_iff b).mpr
      refine ⟨le_rfl,?_⟩
      rintro _ ⟨s,rfl⟩
      change R (.inl i) (w t) - R (.inl i) (w s.val) ≤
        start x u (.inl i) + R (.inl i) (w t)
      have hh : δ ≤ start x u (.inl i) + R (.inl i) (w s.val) := h.2.1 s.val i
      linarith
  · funext j
    cases j with
    | inl i => simp [state,start,pos,hu,raw,forced]; ring
    | inr j => simp [state,start,slack,hu,raw]

end RenewableSelfRevision.Join

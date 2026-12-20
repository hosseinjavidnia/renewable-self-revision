import RenewableSelfRevision.Supply.Survival

noncomputable section
namespace RenewableSelfRevision.Supply.Menu
open Finset Real Entry Entry.Graph Filter Topology Euler UnitLaw
open scoped Classical
variable {S E A J I X : Type} {M : Menu S E A J}
  {o i j k : S} {c : E → ℕ} {D F : Set E} {x : E → ℝ} {a e : E}

theorem concat (h : goes M.toGraph D i j) (hh : goes M.toGraph D j k) : goes M.toGraph D i k := by
  obtain ⟨w,hw,ha⟩ := h
  obtain ⟨v,hv,hb⟩ := hh
  exact ⟨_,hw.join hv,fun e he => (List.mem_append.mp he).elim (ha _) (hb _)⟩

theorem jump (h : e ∈ D) : goes M.toGraph D (M.src e) (M.dst e) :=
  ⟨[e],⟨⟨rfl,trivial⟩,rfl⟩,by simpa⟩

theorem stay : goes M.toGraph D i i := ⟨[],walk.nil ..,by simp⟩

theorem goes_mono (h : goes M.toGraph D i j) (hs : D ⊆ F) : goes M.toGraph F i j := by
  obtain ⟨w,hw,hv⟩ := h
  exact ⟨w,hw,fun e he => hs (hv e he)⟩

def region (M : Menu S E A J) (D : Set E) (i : S) :=
  {e ∈ D | goes M.toGraph D i (M.src e) ∧ goes M.toGraph D (M.dst e) i}

theorem confine (h : goes M.toGraph D j k) (hs : goes M.toGraph D i j)
    (ht : goes M.toGraph D k i) : goes M.toGraph (M.region D i) j k := by
  obtain ⟨w,hw,hv⟩ := h
  induction w generalizing j with
  | nil => exact ⟨[],hw,by simp⟩
  | cons e w ih =>
    have he := hv e List.mem_cons_self
    have hh : goes M.toGraph D i (M.src e) := by rwa [hw.1.1]
    have hu : M.toGraph.walk (M.dst e) k w := ⟨hw.1.2,hw.2⟩
    have hn (a) (ha : a ∈ w) := hv a (List.mem_cons_of_mem _ ha)
    have ha := ih (concat hh (jump he)) hu hn
    have he' : e ∈ M.region D i := ⟨he,hh,concat ⟨w,hu,hn⟩ ht⟩
    have hb := concat (jump (M:=M) he') ha
    rwa [hw.1.1] at hb

theorem region_connected (M : Menu S E A J) (D : Set E) (i : S) :
    M.connected (M.region D i) := by
  rintro j k ⟨e,⟨he,h1,h2⟩,rfl⟩ ⟨a,⟨ha,h3,h4⟩,rfl⟩
  exact confine (concat (concat (jump he) h2) h3) h1 (concat (jump ha) h4)

theorem region_nest (h : a ∈ M.region D i) : M.region D (M.src a) ⊆ M.region D i := by
  rintro e ⟨he,h1,h2⟩
  exact ⟨he,concat h.2.1 h1,concat (concat h2 (jump h.1)) h.2.2⟩

variable [Fintype E]
theorem flow_mono (hx : x ∈ M.flows D) (hs : D ⊆ F) : x ∈ M.flows F :=
  ⟨⟨hx.1.1,fun _ he => hx.1.2 _ (fun h => he (hs h))⟩,hx.2⟩

theorem incoming_live (hx : x ∈ M.flows D) (he : 0 < x e) : outgoing M.toGraph D (M.dst e) := by
  have hh := M.toGraph.positive_dst _ (M.flows_iff.mp hx).1 e he
  obtain ⟨a,_,ha⟩ := (sum_pos_iff_of_nonneg (fun a _ => by
    split; exact hx.1.1.1 _; exact le_rfl)).mp hh
  split at ha
  next h => exact ⟨a,by by_contra hn; exact ha.ne' (hx.1.2 _ hn),h⟩
  exact False.elim (lt_irrefl _ ha)

def prune (M : Menu S E A J) (D : Set E) :=
  {e | ∃ x ∈ M.flows (M.region D (M.src e)), 0 < x e}

theorem prune_in (he : e ∈ M.prune D) : e ∈ M.region D (M.src e) := by
  obtain ⟨x,hx,h⟩ := he
  by_contra hn
  exact h.ne' (hx.1.2 _ hn)

theorem shrink (M : Menu S E A J) (D : Set E) : M.prune D ⊆ D := fun _ h => (prune_in h).1

theorem phase (hd : M.Sector o D) (h : D ⊆ F) (e : E) (he : e ∈ D) :
    D ⊆ M.region F (M.src e) := by
  obtain ⟨x,hx,hu⟩ := hd.full
  intro a ha
  exact ⟨h ha,goes_mono (hd.link _ _ ⟨e,he,rfl⟩ ⟨a,ha,rfl⟩) h,
    goes_mono (hd.link _ _ (incoming_live hx (hu a ha)) ⟨e,he,rfl⟩) h⟩

theorem survive_prune (hd : M.Sector o D) (h : D ⊆ F) : D ⊆ M.prune F := by
  obtain ⟨x,hx,hu⟩ := hd.full
  exact fun e he => ⟨x,flow_mono hx (phase hd h e he),hu e he⟩

theorem stable (M : Menu S E A J) (D : Set E) (n : ℕ) (hn : D.ncard ≤ n) :
    M.prune (M.prune^[n] D) = M.prune^[n] D := by
  induction n generalizing D with
  | zero =>
    exact Set.eq_of_subset_of_ncard_le (M.shrink _) (hn.trans (Nat.zero_le _))
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    by_cases h : M.prune D = D
    · rw [h]
      have he : M.prune^[n] D = D := Function.iterate_fixed h _
      rw [he,h]
    exact ih _ (Nat.le_of_lt_succ ((Set.ncard_lt_ncard
      (Set.ssubset_iff_subset_ne.mpr ⟨M.shrink D,h⟩)).trans_le hn))

def original (M : Menu S E A J) (o : S) := {e | M.toGraph.reaches o (M.src e)}

def core (M : Menu S E A J) (o : S) := M.prune^[Fintype.card E] (M.original o)

theorem final_core (M : Menu S E A J) (o : S) : M.prune (M.core o) = M.core o :=
  M.stable _ _ (by simpa [Nat.card_eq_fintype_card] using Set.ncard_le_card (M.original o))

theorem survives (h : M.Sector o D) : D ⊆ M.core o := by
  unfold core
  induction Fintype.card E with
  | zero =>
    obtain ⟨i,hi,hr⟩ := h.enter
    intro e he
    obtain ⟨w,hw,_⟩ := h.link i (M.src e) hi ⟨e,he,rfl⟩
    exact hr.trans ⟨w,hw⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact survive_prune h ih

theorem retained (he : e ∈ M.core o) : M.Sector o (M.region (M.core o) (M.src e)) := by
  have hh : M.core o ⊆ M.original o := by
    unfold core
    induction Fintype.card E with
    | zero => exact Set.Subset.rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact Set.Subset.trans (M.shrink _) ih
  have ha := prune_in (show e ∈ M.prune (M.core o) by rwa [M.final_core])
  refine ⟨⟨_,⟨e,ha,rfl⟩,hh he⟩,M.region_connected _ _,merge ⟨e,ha⟩ ?_⟩
  intro b hb
  obtain ⟨y,hy,hp⟩ := (show b ∈ M.prune (M.core o) by rw [M.final_core]; exact hb.1)
  exact ⟨_,flow_mono hy (region_nest hb),hp⟩

theorem prune_exact :
    x ∈ M.admitted o ↔ ∃ e ∈ M.core o, x ∈ M.flows (M.region (M.core o) (M.src e)) := by
  constructor
  · rintro ⟨D,hD,hx⟩
    obtain ⟨_,⟨e,he,_⟩,_⟩ := hD.enter
    exact ⟨e,survives hD he,flow_mono hx (phase hD (survives hD) _ he)⟩
  rintro ⟨e,he,hx⟩
  exact ⟨_,retained he,hx⟩

end RenewableSelfRevision.Supply.Menu

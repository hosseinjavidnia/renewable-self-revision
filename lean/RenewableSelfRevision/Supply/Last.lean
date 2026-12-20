import RenewableSelfRevision.Supply.Inventory

noncomputable section
namespace RenewableSelfRevision.Supply.Euler
open Finset Real Entry Entry.Graph Filter Topology
open scoped Classical
variable {S E : Type*} {G : Graph S E} {D : Set E} {c : E → ℕ} {e : E}
  {i j r : S} {k : ℕ}

def goes (G : Graph S E) (D : Set E) (i j : S) :=
  ∃ w, G.walk i j w ∧ ∀ e ∈ w, e ∈ D

def distance (G : Graph S E) (D : Set E) (i j : S) :=
  sInf {n : ℕ | ∃ w : List E, G.walk i j w ∧ (∀ e ∈ w, e ∈ D) ∧ w.length = n}

theorem closer (h : goes G D i r) (hi : i ≠ r) :
    ∃ e ∈ D, G.src e = i ∧ distance G D (G.dst e) r < distance G D i r := by
  let T := {n : ℕ | ∃ w : List E, G.walk i r w ∧ (∀ e ∈ w, e ∈ D) ∧ w.length = n}
  obtain ⟨w,hw,hh⟩ := h
  have hn : T.Nonempty := ⟨_,w,hw,hh,rfl⟩
  obtain ⟨w,hw,hh,hk⟩ := (show distance G D i r ∈ T from Nat.sInf_mem hn)
  cases w with
  | nil => exact False.elim (hi hw.2)
  | cons a w =>
    have hu : distance G D (G.dst a) r ≤ w.length :=
      Nat.sInf_le ⟨w,⟨hw.1.2,hw.2⟩,fun e he => hh e (List.mem_cons_of_mem _ he),rfl⟩
    exact ⟨a,hh a List.mem_cons_self,hw.1.1,by simpa [←hk] using Nat.lt_succ_of_le hu⟩

structure Tree (G : Graph S E) (D : Set E) (r : S) where
  chosen : E → Prop
  step : ∀ e, chosen e → e ∈ D ∧ G.src e ≠ r ∧
    distance G D (G.dst e) r < distance G D (G.src e) r
  live : ∀ i, outgoing G D i → i ≠ r → ∃ e, chosen e ∧ G.src e = i
  unique : ∀ e a, chosen e → chosen a → G.src e = G.src a → e = a

theorem tree (h : ∀ i, outgoing G D i → goes G D i r) : Nonempty (Tree G D r) := by
  let T := {i // outgoing G D i ∧ i ≠ r}
  choose f hf hg hu using fun i : T => closer (h i.val i.property.1) i.property.2
  refine ⟨⟨(fun e => ∃ i, f i = e),?_,?_,?_⟩⟩
  · rintro _ ⟨i,rfl⟩
    exact ⟨hf i,by rw [hg]; exact i.property.2,by rw [hg]; exact hu i⟩
  · intro i hi hh
    exact ⟨_,⟨⟨i,hi,hh⟩,rfl⟩,hg _⟩
  · rintro _ _ ⟨i,rfl⟩ ⟨j,rfl⟩ h
    rw [hg,hg] at h
    exact congrArg f (Subtype.ext h)

variable [Fintype E] {T : Tree G D r}

def safe (T : Tree G D r) (c : E → ℕ) :=
  (∀ e, 0 < c e → e ∈ D) ∧
  ∀ e, T.chosen e → 0 < amount G.src c (G.src e) → 0 < c e

def eligibleMove (T : Tree G D r) (c : E → ℕ) (i : S) (e : E) :=
  G.src e = i ∧ 0 < c e ∧ (T.chosen e → 1 < c e ∨ amount G.src c i = 1)

theorem cut_safe (h : safe T c) (he : eligibleMove T c i e) : safe T (consume c e) := by
  refine ⟨fun a ha => h.1 a (ha.trans_le (consume_le ..)),?_⟩
  intro a ha hh
  have h1 := cut_amount he.2.1 G.src (G.src a)
  have h2 := cut he.2.1 a
  by_cases hz : a = e
  · subst a
    have hu := he.2.2 ha
    rw [he.1] at h1 hh
    simp only [if_true] at h1 h2
    omega
  have hu := h.2 a ha (by omega)
  rw [if_neg hz] at h2
  omega

theorem continue_tour (h : safe T c) (hb : balance G r i c) (hc : 0 < ∑ e, c e) :
    0 < amount G.src c i := by
  by_contra! h0
  by_cases hi : r=i
  · subst i
    have h1 (j : S) : amount G.src c j = amount G.dst c j := Nat.add_right_cancel (hb j)
    have h2 (j : S) : amount G.src c j = 0 := by
      induction hd : distance G D j r using Nat.strong_induction_on generalizing j with
      | h n ih =>
        by_contra hn
        obtain ⟨a,ha,hc⟩ := (amount_pos G.src).mp (Nat.pos_of_ne_zero hn)
        obtain ⟨e,he,hj⟩ := T.live j ⟨a,h.1 _ hc,ha⟩ (by rintro rfl; omega)
        have hk := (T.step _ he).2.2
        rw [hj,hd] at hk
        have hp := h.2 e he (by rw [hj]; exact Nat.pos_of_ne_zero hn)
        have hh := member_le G.dst c e
        rw [←h1,ih _ hk _ rfl] at hh
        omega
    obtain ⟨a,_,ha⟩ := (sum_pos_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hc
    exact ha.not_ge ((member_le G.src c a).trans_eq (h2 _))
  have hh := hb i
  rw [if_neg hi,if_pos rfl] at hh
  omega

end RenewableSelfRevision.Supply.Euler

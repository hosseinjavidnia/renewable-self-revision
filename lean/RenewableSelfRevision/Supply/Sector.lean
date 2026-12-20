import RenewableSelfRevision.Supply.Repeat

noncomputable section
namespace RenewableSelfRevision.Supply.Menu
open Finset Real Entry Entry.Graph Filter Topology Euler UnitLaw
open scoped Classical
variable {S E A J : Type} {D : Set E} {x : E → ℝ} {M : Menu S E A J}
  {a : S → A} {r i : S} {c : E → ℕ} {N : ℕ} {τ : ℕ → S → A}
  {w : List E}

def connected (M : Menu S E A J) (D : Set E) :=
  ∀ i j, outgoing M.toGraph D i → outgoing M.toGraph D j → goes M.toGraph D i j

def accessible (M : Menu S E A J) (i : S) (D : Set E) :=
  ∃ r, outgoing M.toGraph D r ∧ M.toGraph.reaches i r

theorem first_touch (hw : M.toGraph.walk i r w) (hr : outgoing M.toGraph D r) :
    ∃ j v, outgoing M.toGraph D j ∧ M.toGraph.walk i j v ∧
      ∀ e ∈ v, ¬outgoing M.toGraph D (M.src e) := by
  induction w generalizing i with
  | nil => exact ⟨r,[],hr,hw,by simp⟩
  | cons e w ih =>
    by_cases hi : outgoing M.toGraph D i
    · exact ⟨i,[],hi,walk.nil ..,by simp⟩
    obtain ⟨j,v,hj,hv,hh⟩ := ih (i:=M.dst e) ⟨hw.1.2,hw.2⟩
    refine ⟨j,e::v,hj,⟨⟨hw.1.1,hv.1⟩,hv.2⟩,?_⟩
    intro a ha
    rcases List.mem_cons.mp ha with rfl|ha
    · rwa [hw.1.1]
    exact hh _ ha

def prefixFits (M : Menu S E A J) (τ : ℕ → S → A) (N : ℕ) (w : List E) :=
  ∀ u : List E, ∀ e v, w=u++e::v → τ (v.length%N) (M.src e) = M.plan e

theorem install (τ : ℕ → S → A) (hw : ∀ e ∈ w, ¬outgoing M.toGraph D (M.src e))
    (hN : w.length ≤ N) :
    ∃ σ, M.prefixFits σ N w ∧ ∀ j i, outgoing M.toGraph D i → σ j i = τ j i := by
  induction w with
  | nil => exact ⟨τ,fun u _ _ h => by simp at h,fun _ _ _ => rfl⟩
  | cons e w ih =>
    have hh : w.length < N := hN
    obtain ⟨σ,hs,hh'⟩ := ih (fun a ha => hw a (List.mem_cons_of_mem _ ha)) hh.le
    let patch (j : ℕ) (i : S) := if j=w.length ∧ i=M.src e then M.plan e else σ j i
    refine ⟨patch,?_,fun j i hi => (if_neg ?_).trans (hh' j i hi)⟩
    · intro u a v hv
      cases u with
      | nil =>
        simp only [List.nil_append,List.cons.injEq] at hv
        obtain ⟨rfl,rfl⟩ := hv
        simp [patch,Nat.mod_eq_of_lt hh]
      | cons b u =>
        simp only [List.cons_append,List.cons.injEq] at hv
        have hlt : v.length < w.length := by rw [hv.2,List.length_append,List.length_cons]; omega
        exact (if_neg (fun h => hlt.ne ((Nat.mod_eq_of_lt (hlt.trans hh)).symm.trans h.1))).trans
          (hs u a v hv.2)
    · exact fun h => hw e List.mem_cons_self (h.2 ▸ hi)

variable [Fintype E]
structure Sector (M : Menu S E A J) (i : S) (D : Set E) : Prop where
  enter : M.accessible i D
  link : M.connected D
  full : ∃ y ∈ M.flows D, ∀ e ∈ D, 0 < y e

theorem cycle_same (hx : x ∈ M.flows D) (hc : integralCounts x N c)
    {σ : ℕ → S → A} (ht : ∀ j i, outgoing M.toGraph D i → σ j i = τ j i) :
    M.cycleMass r σ N c = M.cycleMass r τ N c := by
  apply mass_local
  intro j hj e he
  have hh : e ∈ D := by
    by_contra hn
    exact ((counts_pos hc _).mp he).ne' (hx.1.2 e hn)
  unfold select
  rw [ht j _ ⟨e,hh,rfl⟩]

variable [Fintype S] [Fintype A] [Fintype J]

theorem ring (hd : M.Sector i D) (hx : x ∈ M.flows D) {b : ℝ} (hb : b < M.value x)
    {U : Set (E → ℝ)} (hU : IsOpen U) (hu : x ∈ U) :
    ∃ (r : S) (w : List E) (z : E → ℝ) (N : ℕ) (c : E → ℕ) (σ : ℕ → S → A),
      M.toGraph.walk i r w ∧ w.length ≤ N ∧ z ∈ U ∧ z ∈ M.flows D ∧ integralCounts z N c ∧
      M.prefixFits σ N w ∧ exp (N*b) ≤ M.cycleMass r σ N c := by
  obtain ⟨r,hr,w,hw⟩ := hd.enter
  obtain ⟨j,v,hj,hv,hv'⟩ := first_touch hw hr
  obtain ⟨y,hy,hy'⟩ := hd.full
  obtain ⟨e,_,_⟩ := hr
  obtain ⟨z,N,c,τ,hn,hz,hf,hc,_,hb'⟩ := block (fun k hk => hd.link k j hk hj)
    hx hy hy' (fun _ => M.plan e) hb hU hu v.length
  obtain ⟨σ,hs,ht⟩ := install τ hv' hn
  exact ⟨j,v,z,N,c,σ,hv,hn,hz,hf,hc,hs,hb'.trans_eq (cycle_same hf hc ht).symm⟩

end RenewableSelfRevision.Supply.Menu

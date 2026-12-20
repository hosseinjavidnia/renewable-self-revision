import RenewableSelfRevision.Chamber.Registry

/-! A fuel-only clock path that preserves the nonwork coordinates.
All operations, including the readout, are actual enabled transitions. -/
noncomputable section
namespace RenewableSelfRevision.Chamber
open scoped Classical
variable {I J O : Type}
variable {C : Capacity I J} {p : Price I J O} {s : Step I J O}
  {x y : State I J} {w : List (Step I J O)}
variable {c : I} {q : I → I → ℝ} {r : Rates I J}

def atWork (x : State I J) (w : ℕ) := {x with work := w}

theorem fuel (hx : Bounded C x) (hl : Live C x) (ha : x.active = some c)
    (hw : x.work < C.work) :
    Enabled C p ⟨x,c,.reaction .input⟩ ∧
    out p ⟨x,c,.reaction .input⟩ = atWork x (x.work+1) := by
  refine ⟨⟨hx,hl,ha,trivial,Nat.zero_le _,?_,hx.2.1,hx.2.2.1,?_⟩,?_⟩
  · exact hw
  · simpa only [out,slots,add_zero] using hx.2.2.2
  simp [out,edit,react,atWork,input,cost,fee,slots]

theorem read (hx : Bounded C x) (hl : Live C x) (ha : x.active = some c)
    (hw : p.read + p.monitor ≤ x.work) :
    Enabled C p ⟨x,c,.reaction .readout⟩ ∧
    out p ⟨x,c,.reaction .readout⟩ = atWork x (x.work-(p.read+p.monitor)) := by
  refine ⟨⟨hx,hl,ha,trivial,hw,?_,hx.2.1,hx.2.2.1,?_⟩,?_⟩
  · exact (Nat.sub_le _ _).trans hx.1
  · simpa only [out,slots,add_zero] using hx.2.2.2
  simp [out,edit,react,atWork,input,cost,fee,slots]

def filling (x : State I J) (c : I) : ℕ → List (Step I J O)
  | 0 => []
  | n+1 => ⟨x,c,.reaction .input⟩ :: filling (atWork x (x.work+1)) c n

theorem refill (p : Price I J O) (hx : Bounded C x) (hl : Live C x) (ha : x.active = some c)
    {n : ℕ} (ht : x.work+n ≤ C.work) :
    Steps C p x (filling x c n) (atWork x (x.work+n)) ∧
    tally takes (filling (O:=O) x c n) = n := by
  induction n generalizing x with
  | zero => exact ⟨.nil _,rfl⟩
  | succ n ih =>
    obtain ⟨hh,he⟩ := fuel (p:=p) hx hl ha (by omega)
    have hf := hh.fit
    rw [he] at hf
    obtain ⟨hh',hc⟩ := ih hf hl ha (by simp only [atWork]; omega)
    have hu : atWork (atWork x (x.work+1)) ((atWork x (x.work+1)).work+n) =
        atWork x (x.work+(n+1)) := by simp [atWork]; omega
    rw [hu] at hh'
    refine ⟨.cons hh (he.symm ▸ hh'),?_⟩
    simp only [filling,tally,List.map_cons,List.sum_cons,takes,input] at hc ⊢
    omega

theorem slots_live (p : Price I J O) (q : I → I → ℝ) (x : State I J) (n : ℕ)
    (hi : 0 < r.input c) :
    List.Forall₂ (respects p q)
      (List.replicate n ⟨r,.wait,.input⟩) (filling x c n) := by
  induction n generalizing x with
  | zero => exact .nil
  | succ n ih =>
    rw [List.replicate_succ,filling]
    exact .cons ⟨rfl,hi,rfl⟩ (ih _)

end RenewableSelfRevision.Chamber

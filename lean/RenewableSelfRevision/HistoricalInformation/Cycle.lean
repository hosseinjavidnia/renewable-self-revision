import RenewableSelfRevision.HistoricalInformation.Comparison

noncomputable section
namespace RenewableSelfRevision.HistoricalInformation
open Set
open scoped Classical

variable {H M : Type*}

def duel (edges : Set (H × H)) (x : H) (q : edges) : ℝ :=
  if x = q.val.1 then 0 else if x = q.val.2 then 1 else 1/2

theorem duel_range (edges : Set (H × H)) (x : H) (q : edges) :
    duel edges x q ∈ Icc (0:ℝ) 1 := by unfold duel;split_ifs <;>norm_num

theorem realizes (edges : Set (H × H)) (ne : ∀ q ∈ edges, q.1 ≠ q.2) (m : H → M) :
    Proper (duel edges) (1/4) m ↔ ∀ q ∈ edges, m q.1 ≠ m q.2 := by
  constructor
  · intro hm q hq he
    have hh := hm q.2 q.1 he.symm ⟨q,hq⟩
    norm_num [duel,(ne _ hq).symm] at hh
  · intro h x y he q
    have hh : x = q.val.2 → y = q.val.1 → False := by
      intro hx hy
      rw [hx,hy] at he
      exact h _ q.property he.symm
    unfold duel
    split_ifs <;>first | norm_num;done | exact (hh (by assumption) (by assumption)).elim

def edges : Set (Fin 5 × Fin 5) := {q | q.1 + 1 = q.2}
def edge (x y : Fin 5) := x+1 = y ∨ y+1 = x

theorem cycle (m : Fin 5 → M) :
    Proper (duel edges) (1/4) m ↔ ∀ i, m i ≠ m (i+1) := by
  have hn : ∀ q ∈ edges, q.1 ≠ q.2 := by
    rintro ⟨x,y⟩ (h : x+1 = y);subst y;exact (by decide : ∀ z : Fin 5,z ≠ z+1) x
  rw [realizes _ hn]
  refine ⟨fun h i => h (i,i+1) rfl,?_⟩
  rintro h ⟨x,y⟩ (e : x+1 = y)
  subst y;exact h x

theorem clique : edge 0 1 ∧ ∀ x y z, edge x y → edge x z → ¬edge y z := by
  unfold edge
  decide +kernel

theorem two_fail (m : Fin 5 → Bool) : ¬ Proper (duel edges) (1/4) m := by
  rw [cycle]
  intro h
  have a : m 0 = m 2 := by
    have h₁ : m 0 ≠ m 1 := h 0
    have h₂ : m 1 ≠ m 2 := h 1
    cases h' : m 1 <;>simp [h'] at h₁ h₂ <;>simp [h₁,h₂]
  have b : m 2 = m 4 := by
    have h₁ : m 2 ≠ m 3 := h 2
    have h₂ : m 3 ≠ m 4 := h 3
    cases h' : m 3 <;>simp [h'] at h₁ h₂ <;>simp [h₁,h₂]
  exact h 4 (b.symm.trans a.symm)

theorem three_work : ∃ m : Fin 5 → Fin 3, Proper (duel edges) (1/4) m := by
  let m := fun x : Fin 5 => (if x=4 then (2:Fin 3) else ⟨x.val%2, by omega⟩)
  refine ⟨m, (cycle m).mpr ?_⟩
  unfold m
  decide +kernel

/-- At each endpoint the law of a binary memory symbol is Bernoulli with
parameter 0, 1/2 or 1. The conditional decision probabilities distinguish
every pair of histories, with error at most a third. -/
def mean (x : Fin 3) (a b : ℝ) : ℝ :=
  if x=0 then a else if x=1 then (a+b)/2 else b

theorem random_pair (x y : Fin 3) (h : x ≠ y) :
    ∃ a b : ℝ, a ∈ Icc (0:ℝ) 1 ∧ b ∈ Icc (0:ℝ) 1 ∧
      mean x a b ≤ 1/3 ∧ 1-1/3 ≤ mean y a b := by
  fin_cases x <;>fin_cases y <;>first
    | exact (h rfl).elim
    | (refine ⟨1/3,1,?_,?_,?_,?_⟩ <;>norm_num [mean]);done
    | (refine ⟨1,1/3,?_,?_,?_,?_⟩ <;>norm_num [mean]);done
    | (refine ⟨2/3,0,?_,?_,?_,?_⟩ <;>norm_num [mean]);done
    | (refine ⟨0,2/3,?_,?_,?_,?_⟩ <;>norm_num [mean])

end RenewableSelfRevision.HistoricalInformation

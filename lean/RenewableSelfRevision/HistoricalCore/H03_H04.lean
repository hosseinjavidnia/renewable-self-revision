import RenewableSelfRevision.HistoricalCore.S012_007_010
import RenewableSelfRevision.HistoricalCore.S012_009

/-! H03–04. Repeated obligatory depletion. A different feasibility operator
allowing repeated protected intervals with a registered reactivation edge. -/
noncomputable section
namespace RenewableSelfRevision.HistoricalCore
open Real Set
open scoped Classical

variable {S A : Type*}

theorem loses (D : Test S A) {C : Set S} (hc : D.feasible C) (q : S → ℝ)
    {δ m : ℝ} (hd : 0 < δ) (floor : ∀ x ∈ C, m ≤ q x)
    (loss : ∀ x ∈ C, ∃ a, D.ask x a ∧ ∀ y ∈ C, D.step x a y → q y ≤ q x - δ) :
    C = ∅ := by
  apply eq_empty_of_forall_notMem
  intro x hx
  have fall (n : ℕ) : ∃ y ∈ C, q y ≤ q x - n*δ := by
    induction n with
    | zero => exact ⟨x,hx,by simp⟩
    | succ n ih =>
      obtain ⟨u,hu,he⟩ := ih
      obtain ⟨a,ha,hl⟩ := loss u hu
      obtain ⟨v,hv,hs⟩ := (hc hu).2 a ha
      exact ⟨v,hv,by push_cast; linarith [hl v hv hs]⟩
  obtain ⟨n,hn⟩ := exists_nat_gt ((q x - m) / δ)
  obtain ⟨y,hy,he⟩ := fall n
  linarith [floor y hy,(div_lt_iff₀ hd).mp hn]

/-- States are tagged by regime and protocol phase. The relations same
and move include their target regime, safety, schedule and payment checks. -/
structure Modes (S A : Type*) where
  active : Set S
  rest : Set S
  separate : Disjoint active rest
  probe : S → S → Prop
  same : S → S → Prop
  request : S → A → Prop
  move : S → A → S → Prop
  restart : S → A
  registered : ∀ x ∈ rest, request x (restart x)

namespace Modes
variable (M : Modes S A)

def extended : Test S (S ⊕ A) where
  eligible := M.active ∪ M.rest
  ask x
    | .inl d => M.probe x d ∨ (x ∈ M.rest ∧ d = x)
    | .inr a => M.request x a
  step x a y := match a with
    | .inl d => y ∈ M.active ∧
        (if x ∈ M.rest then M.move d (M.restart x) y else M.same d y)
    | .inr e => M.move x e y ∧ (x ∈ M.rest → e = M.restart x → y ∈ M.active)

def ordinary : Test S (S ⊕ A) where
  eligible := M.active
  ask x
    | .inl d => M.probe x d
    | .inr e => M.request x e
  step x a y := match a with
    | .inl d => y ∈ M.active ∧ M.same d y
    | .inr e => M.move x e y

theorem clauses (W : Set S) (x : S) :
    x ∈ M.extended.pre W ↔
      x ∈ M.active ∪ M.rest ∧
      (x ∈ M.active → ∀ d, M.probe x d → ∃ y ∈ W, y ∈ M.active ∧ M.same d y) ∧
      (x ∈ M.rest → ∀ d, M.probe x d ∨ d = x →
        ∃ y ∈ W, y ∈ M.active ∧ M.move d (M.restart x) y) ∧
      (∀ a, M.request x a → ∃ y ∈ W, M.move x a y) := by
  constructor
  · rintro ⟨he,h⟩
    refine ⟨he,?_,?_,?_⟩
    · intro ha d hd
      have hr := Set.disjoint_left.mp M.separate ha
      simpa only [extended,if_neg hr] using h (.inl d) (.inl hd)
    · intro hr d hd
      simpa only [extended,if_pos hr] using h (.inl d)
        (hd.imp_right (fun e => ⟨hr,e⟩))
    intro a ha
    obtain ⟨y,hy,hs⟩ := h (.inr a) ha
    exact ⟨y,hy,hs.1⟩
  rintro ⟨he,ha,hr,h⟩
  refine ⟨he,?_⟩
  rintro (d|a) hd
  · by_cases hm : x ∈ M.rest
    · simpa only [extended,if_pos hm] using hr hm d (hd.imp_right And.right)
    have he' := (mem_union _ _ _).mp he
    simpa only [extended,if_neg hm] using ha (he'.resolve_right hm) d
      (hd.resolve_right (fun hh => hm hh.1))
  by_cases hm : x ∈ M.rest ∧ a = M.restart x
  · obtain ⟨y,hy,hact,hs⟩ := hr hm.1 x (.inr rfl)
    exact ⟨y,hy,hm.2.symm ▸ hs,fun _ _ => hact⟩
  obtain ⟨y,hy,hs⟩ := h a hd
  exact ⟨y,hy,hs,fun hr' he' => False.elim (hm ⟨hr',he'⟩)⟩

theorem reduces (he : M.rest = ∅) : M.extended = M.ordinary := by
  unfold extended ordinary
  congr 1
  · simp [he]
  · funext x a
    cases a <;> simp [he]
  · funext x a y
    cases a <;> simp [he]

theorem blocked [Fintype S] {x : S} (hx : x ∈ M.rest)
    (none : ∀ y ∈ M.active, ¬M.move x (M.restart x) y) :
    x ∉ M.extended.core := by
  intro hc
  obtain ⟨y,_,ha,hm⟩ := ((M.clauses _ _).mp (M.extended.works hc)).2.2.1 hx x (.inr rfl)
  exact none y ha hm

/-- Two regimes with a separate damage flag. The single outgoing edge
in each is predeclared. Verification of each paid physical path precedes
the formation of these relations. -/
def pair : Modes (Bool × Bool) Unit where
  active := {(true,false)}
  rest := {(false,false)}
  separate := by simp
  probe x d := d = (x.1,true)
  same d y := d = (true,true) ∧ y = (true,false)
  request _ _ := True
  move x _ y := y = (!x.1,false)
  restart _ := ()
  registered _ _ := trivial

theorem pairWorks :
    (true,false) ∈ pair.extended.core ∧ (false,false) ∈ pair.extended.core ∧
    pair.ordinary.core = ∅ := by
  let C := pair.active ∪ pair.rest
  have hw : pair.extended.feasible C := by
    intro x hx
    rw [pair.clauses]
    refine ⟨hx,?_,?_,?_⟩
    · intro h d hd
      exact ⟨(true,false),by simp [C,pair],by simp [pair],by simp_all [pair]⟩
    · intro h d hd
      exact ⟨(true,false),by simp [C,pair],by simp [pair],by rcases hd with hd|hd <;>
        simp_all [pair]⟩
    intro _ _
    exact ⟨(!x.1,false),by cases hx <;> simp_all [pair,C],rfl⟩
  refine ⟨pair.extended.greatest.mpr ⟨C,by simp [C,pair],hw⟩,
    pair.extended.greatest.mpr ⟨C,by simp [C,pair],hw⟩,?_⟩
  apply eq_empty_of_forall_notMem
  intro x hx
  obtain ⟨ha,h⟩ := pair.ordinary.works hx
  obtain ⟨y,hy,hs⟩ := h (.inr ()) trivial
  have hb := (pair.ordinary.works hy).1
  simp [ordinary,pair] at ha hb hs
  simp [ha,hb] at hs

theorem competing :
    (3:ℝ)/4 < exp (-1/10) ∧ (1:ℝ)/4 < Renewal.pulse 10 1 (1/10) ∧
      Renewal.pulse 10 1 (1/10) = 10/11 * (1-exp (-11/10)) := by
  have h : exp (-11/10) ≤ 1/2 := by
    rw [show (-11:ℝ)/10 = -(11/10) by ring,exp_neg]
    exact inv_le_of_inv_le₀ (by norm_num) (by linarith [add_one_le_exp (11/10)])
  rw [Renewal.pulse_eq _ (by norm_num) (by norm_num)]
  norm_num
  constructor
  · linarith [add_one_le_exp (-1/10)]
  rw [←neg_div]
  linarith

end Modes
end RenewableSelfRevision.HistoricalCore

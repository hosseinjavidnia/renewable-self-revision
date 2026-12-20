import RenewableSelfRevision.Entry.Lower

/-! A finite disjoint list of entries, each with its own positive-edge graph.
The exponent uses extended reals, including the empty maximum. -/
set_option autoImplicit false
noncomputable section
namespace RenewableSelfRevision.Entry
open Filter Finset Real Markov Graph
open scoped Topology Classical
variable {Ω X : Type*} {S E : Ω → Type*} [∀ ω, Fintype (E ω)]
  [NormedAddCommGroup X]

structure Campaign (S E : Ω → Type*) [∀ ω, Fintype (E ω)]
    (X : Type*) [NormedAddCommGroup X] where
  ticket : ∀ ω, Ticket (S ω) (E ω) X
  entry : Ω → ℕ → ℝ
  beta : Ω → ℝ
  positive : ∀ ω n, 0 < entry ω n
  price : ∀ ω, Tendsto (fun n : ℕ => log (entry ω n)/n) atTop (𝓝 (-beta ω))

namespace Campaign
variable (P : Campaign S E X) (C : Set X)
variable [Fintype Ω] [NormedSpace ℝ X]

def Z (ε : ℝ) (n : ℕ) := ∑ ω, P.entry ω n * (P.ticket ω).mass C ε n

theorem finite_test (n : ℕ) :
    0 < P.Z C 0 n ↔ ∃ ω, ∃ w, List.length w = n ∧
      (P.ticket ω).graph.valid (P.ticket ω).start w ∧
      0 < (P.ticket ω).terminal ((P.ticket ω).graph.last (P.ticket ω).start w) ∧
      (P.ticket ω).measured w ∈ C := by
  rw [Z,sum_pos_iff_of_nonneg fun ω _ => mul_nonneg (P.positive ω n).le
    ((P.ticket ω).mass_nn _ _ _)]
  simp only [mem_univ,true_and,mul_pos_iff_of_pos_left (P.positive _ _),Ticket.mass_exact]

theorem mono (n : ℕ) {ε η : ℝ} (h : ε ≤ η) : P.Z C ε n ≤ P.Z C η n := by
  apply sum_le_sum
  intro ω _
  apply mul_le_mul_of_nonneg_left _ (P.positive _ _).le
  apply sum_le_sum_of_subset_of_nonneg
  · intro w hw
    obtain ⟨hl,hv,ht,y,hy,hd⟩ := (P.ticket ω).mem_words.mp hw
    exact (P.ticket ω).mem_words.mpr ⟨hl,hv,ht,y,hy,hd.trans h⟩
  · exact fun w _ _ => (P.ticket ω).value_nn w

variable [∀ ω, Fintype (S ω)] (M a : ℕ)

def scores := ⋃ ω, (fun x => (P.ticket ω).graph.entropy x - P.beta ω) ''
  {x | (P.ticket ω).allowed M a C x}

def best : EReal := sSup ((fun r : ℝ => (r:EReal)) '' P.scores C M a)

omit [Fintype Ω] [NormedSpace ℝ X] in
theorem mem_scores {q : ℝ} : q ∈ P.scores C M a ↔
    ∃ ω x, (P.ticket ω).allowed M a C x ∧ (P.ticket ω).graph.entropy x - P.beta ω = q := by
  simp [scores]

omit [NormedSpace ℝ X] in
theorem maximum (hc : IsClosed C) :
    (P.scores C M a = ∅ ∧ P.best C M a = ⊥) ∨
    ∃ ω x, (P.ticket ω).allowed M a C x ∧
      P.best C M a = (((P.ticket ω).graph.entropy x - P.beta ω : ℝ) : EReal) := by
  have hk : IsCompact (P.scores C M a) := isCompact_iUnion fun ω =>
    ((P.ticket ω).compact M a C hc).image
      ((P.ticket ω).graph.entropy_continuous.sub continuous_const)
  rcases Set.eq_empty_or_nonempty (P.scores C M a) with h|h
  · exact Or.inl ⟨h,by simp [best,h]⟩
  obtain ⟨v,hv,he⟩ := hk.exists_isMaxOn h continuous_id.continuousOn
  obtain ⟨ω,x,hx,rfl⟩ := (mem_scores _ _ _ _).mp hv
  right
  refine ⟨ω,x,hx,le_antisymm (sSup_le ?_) (le_sSup ⟨_,hv,rfl⟩)⟩
  rintro _ ⟨r,hr,rfl⟩
  exact EReal.coe_le_coe (he hr)

omit [Fintype Ω] [NormedSpace ℝ X] in
theorem beat {q : ℝ} (h : (q:EReal) < P.best C M a) :
    ∃ ω x, (P.ticket ω).allowed M a C x ∧ q < (P.ticket ω).graph.entropy x - P.beta ω := by
  by_contra! h'
  apply h.not_ge
  apply sSup_le
  rintro _ ⟨r,hr,rfl⟩
  obtain ⟨ω,x,hx,rfl⟩ := (P.mem_scores C M a).mp hr
  exact EReal.coe_le_coe (h' ω x hx)

omit [Fintype Ω] [NormedSpace ℝ X] in
theorem bounded {q : ℝ} (h : P.best C M a < (q:EReal)) (ω : Ω)
    (x : E ω → ℝ) (hx : (P.ticket ω).allowed M a C x) :
    (P.ticket ω).graph.entropy x - P.beta ω < q := by
  have hm := (P.mem_scores C M a).mpr ⟨ω,x,hx,rfl⟩
  exact EReal.coe_lt_coe_iff.mp (lt_of_le_of_lt (b := P.best C M a) (le_sSup ⟨_,hm,rfl⟩) h)

end Campaign
end RenewableSelfRevision.Entry

import RenewableSelfRevision.Learning.Gate
import RenewableSelfRevision.Admission.Branches
import RenewableSelfRevision.Admission.Margins

namespace RenewableSelfRevision.Admission
open RenewableSelfRevision.Learning Set
noncomputable section
open scoped Classical
variable {B : Type*}

theorem first_best (ok : B → Prop) [DecidablePred ok] (s : B → ℝ)
    {l : List B} {w : B} (h : chooseBundle ok s l = some w) :
    ∃ a b : List B, l = a ++ w :: b ∧ ∀ x ∈ a, ok x → s x < s w := by
  induction l with
  | nil => simp [chooseBundle] at h
  | cons x l ih =>
    rw [chooseBundle] at h
    by_cases hx : ok x
    · rw [if_pos hx] at h
      cases hl : chooseBundle ok s l with
      | none =>
        rw [hl] at h
        have h' : x = w := Option.some.inj h
        exact ⟨[],l,by simp [h'],by simp⟩
      | some z =>
        rw [hl] at h
        change (if s z ≤ s x then some x else some z) = some w at h
        split at h
        · exact ⟨[],l,by simp [Option.some.inj h],by simp⟩
        · rename_i hn
          obtain rfl : z = w := Option.some.inj h
          obtain ⟨a,b,he,hb⟩ := ih hl
          refine ⟨x::a,b,by simp [he],?_⟩
          intro y hy hy'
          rcases List.mem_cons.mp hy with rfl|ha
          · exact lt_of_not_ge hn
          exact hb y ha hy'
    rw [if_neg hx] at h
    obtain ⟨a,b,he,hb⟩ := ih h
    refine ⟨x::a,b,by simp [he],?_⟩
    intro y hy hy'
    rcases List.mem_cons.mp hy with rfl|ha
    · exact (hx hy').elim
    exact hb y ha hy'

variable {Θ Y J : Type*}

/-- Primitive laws can couple posteriors, rates and all evaluation costs. -/
structure Library (B Θ Y J : Type*) where
  paid : B → Prop
  box : Set Θ
  evaluated : List B
  chance : B → Θ → Y → ℝ
  actual : B → Θ → ℝ
  margin : B → Θ → Y → J → ℝ
  base : Θ → ℝ
  upper : ℝ
  lower : B → ℝ
  floor : B → Y → J → ℝ
  baseOK : ∀ t ∈ box, base t ≤ upper
  lowerOK : ∀ b ∈ evaluated, ∀ t ∈ box, lower b ≤ actual b t
  floorOK : ∀ b ∈ evaluated, ∀ t ∈ box, ∀ y, 0 < chance b t y →
    ∀ j, floor b y j ≤ margin b t y j

namespace Library
variable (L : Library B Θ Y J)
def eligible (b : B) : Prop :=
  L.paid b ∧ L.upper < L.lower b ∧
  ∀ y, (∃ t ∈ L.box, 0 < L.chance b t y) → ∀ j, 0 ≤ L.floor b y j

def select := chooseBundle L.eligible L.lower L.evaluated

theorem fallback (h : L.select = none) : ∀ b ∈ L.evaluated, ¬L.eligible b := by
  have ha := chosen_spec L.eligible L.lower L.evaluated
  rwa [← select,h,chosen] at ha

theorem allocation {b : B} (hb : L.select = some b) {t : Θ} (ht : t ∈ L.box) :
    L.paid b ∧ L.base t < L.actual b t ∧
    (∀ y, 0 < L.chance b t y → ∀ j, 0 ≤ L.margin b t y j) ∧
    (∀ x ∈ L.evaluated, L.eligible x → L.lower x ≤ L.lower b) ∧
    (∃ a c : List B, L.evaluated = a ++ b :: c ∧
      ∀ x ∈ a, L.eligible x → L.lower x < L.lower b) := by
  have ha := chosen_spec L.eligible L.lower L.evaluated
  rw [← select,hb,chosen] at ha
  obtain ⟨hp,⟨hw,hl,hf⟩,hx⟩ := ha
  exact ⟨hw,(L.baseOK t ht).trans_lt (hl.trans_le (L.lowerOK b hp t ht)),
    fun y hy j => (hf y ⟨t,ht,hy⟩ j).trans (L.floorOK b hp t ht y hy j),
    hx, first_best _ _ hb⟩

theorem selected_floor {b : B} (hb : b ∈ L.evaluated) (he : L.eligible b) :
    ∃ w, L.select = some w ∧ L.lower b ≤ L.lower w ∧
      ∀ t ∈ L.box, L.lower b ≤ L.actual w t := by
  cases h : L.select with
  | none => exact (L.fallback h b hb he).elim
  | some w =>
    have ha := chosen_spec L.eligible L.lower L.evaluated
    rw [← select,h,chosen] at ha
    have hh := ha.2.2 b hb he
    exact ⟨w,rfl,hh,fun t ht => hh.trans (L.lowerOK _ ha.1 t ht)⟩

end Library

/-- Pre-evaluation comparison applies directly to the mass of the full
composed law. It also works for a tagged return event. -/
theorem strict {x y l u : ℝ} (hx : l ≤ x) (hy : y ≤ u) (h : u < l) : y < x :=
  hy.trans_lt (h.trans_le hx)

end
end RenewableSelfRevision.Admission

import RenewableSelfRevision.Chamber.Latch
import RenewableSelfRevision.Chamber.Support

/-! A finite funded call: feasibility of the ordered program is distinct
from the ability to buy every individual refill. -/
noncomputable section
namespace RenewableSelfRevision.Chamber
open scoped Classical
variable {I J O : Type}
namespace Refill
open MeasureTheory ProbabilityTheory Set Renewal Counting
open scoped ENNReal
variable {Ω : Type*} [MeasurableSpace Ω] {S : Type} [MeasurableSpace S]
  {μ : Measure Ω} {K : ℕ → Kernel S S} {X : ℕ → Ω → S} {alive : ℕ → Set Ω}

def plan (B F : ℕ → Kernel S S) (n : ℕ) :=
  ((List.range n).flatMap (fun j => [B j,F j])) ++ [B n]

theorem factors (B F : ℕ → Kernel S S)
    (hb : ∀ i, K (2*i) = B i) (hf : ∀ i, K (2*i+1) = F i) (n : ℕ) :
    terms K (2*n+1) = plan B F n := by
  have he (m : ℕ) :
      terms K (2*m) = (List.range m).flatMap (fun j => [B j,F j]) := by
    induction m with
    | zero => simp [terms]
    | succ m ih =>
      rw [Nat.mul_succ,show 2*m+2 = 2*m+1+1 from rfl,terms,List.range_succ,
        List.range_succ,List.map_append,List.map_append]
      rw [terms] at ih
      rw [ih,List.range_succ,List.flatMap_append]
      simp [hb,hf]
  rw [terms,List.range_succ,List.map_append]
  unfold terms at he
  rw [he,plan]
  simp [hb]

theorem bounded_time (A : Set Ω) (T : Ω → ℝ) :
    0 < μ A ↔ ∃ m : ℕ, 0 < μ {ω | ω ∈ A ∧ T ω ≤ m} := by
  constructor
  · intro hp
    by_contra hb
    have hu : A = ⋃ m : ℕ, {ω | ω ∈ A ∧ T ω ≤ m} := by
      ext ω
      simp only [mem_iUnion,mem_setOf_eq]
      constructor
      · intro h
        obtain ⟨m,hm⟩ := exists_nat_ge (T ω)
        exact ⟨m,h,hm⟩
      rintro ⟨_,h,_⟩
      exact h
    rw [hu] at hp
    have hz (m : ℕ) : μ {ω | ω ∈ A ∧ T ω ≤ m} = 0 :=
      le_antisymm (not_lt.mp fun h => hb ⟨m,h⟩) bot_le
    exact hp.ne' (measure_iUnion_null hz)
  rintro ⟨_,hp⟩
  exact hp.trans_le (measure_mono fun _ h => h.1)

theorem criterion (B F : ℕ → Kernel S S) (h : Restart μ K X alive)
    (hb : ∀ i, K (2*i) = B i) (hf : ∀ i, K (2*i+1) = F i)
    (n : ℕ) (T : Ω → ℝ) :
    μ (alive (2*n+1)) = advance (plan B F n) (μ.map (X 0)) univ ∧
    ((∃ m : ℕ, 0 < μ {ω | ω ∈ alive (2*n+1) ∧ T ω ≤ m}) ↔
      0 < (μ.map (X 0)) (canFinish (plan B F n) univ)) := by
  have he := h.probability (2*n+1)
  rw [product,factors B F hb hf] at he
  exact ⟨he,by rw [← bounded_time,he,advance_pos _ _ MeasurableSet.univ]⟩

end Refill
end RenewableSelfRevision.Chamber

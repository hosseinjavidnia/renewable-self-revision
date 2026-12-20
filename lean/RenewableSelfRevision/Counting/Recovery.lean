import RenewableSelfRevision.Counting.Access

/-! Hit an eligible endpoint before a prohibited one. An initially
eligible endpoint needs no step. A countdown can be part of the state. -/
noncomputable section
namespace RenewableSelfRevision.Counting
open Filter Topology Renewal Finset
open scoped Classical
variable {S : Type} [Fintype S] {K : S → S → ℝ} {μ : S → ℝ}
namespace Recovery
open Renewal.Hit
variable (G B : Set S)

def award (i : S) : ℝ := if i ∈ G then 1 else 0
def advance (K : S → S → ℝ) (i j : S) :=
  if i ∈ G ∨ i ∈ B then 0 else K i j

def recover (K : S → S → ℝ) := eventual (advance G B K) (award G)

def step (K : S → S → ℝ) (v : S → ℝ) (i : S) : ℝ :=
  if i ∈ G then 1 else if i ∈ B then 0 else ∑ j, K i j * v j

omit [Fintype S] in
theorem nonneg (h : ∀ i j, 0 ≤ K i j) (i j : S) : 0 ≤ advance G B K i j := by
  rw [advance]
  split <;> simp [h]

omit [Fintype S] in
theorem grant (i : S) : 0 ≤ award G i := by
  rw [award]
  split <;> simp

theorem cap (h : ∀ i, ∑ j, K i j ≤ 1) (i : S) :
    award G i + ∑ j, advance G B K i j ≤ 1 := by
  by_cases hg : i ∈ G
  · simp [award,advance,hg]
  by_cases hb : i ∈ B
  · simp [award,advance,hg,hb]
  simpa [award,advance,hg,hb] using h i

theorem row (v : S → ℝ) (i : S) :
    step G B K v i = award G i + ∑ j, advance G B K i j * v j := by
  by_cases hg : i ∈ G
  · simp [step,award,advance,hg]
  by_cases hb : i ∈ B <;> simp [step,award,advance,hg,hb]

theorem complete (h : ∀ i j, 0 ≤ K i j) (hs : ∀ i, ∑ j, K i j ≤ 1) :
    let r := recover G B K
    0 ≤ r ∧ r = step G B K r ∧ (∀ v, 0 ≤ v → step G B K v ≤ v → r ≤ v) ∧
    ∀ x, 0 < r x ↔ ∃ y ∈ G, follows (advance G B K) x y := by
  let hn := nonneg G B h
  let hh := cap G B hs
  refine ⟨?_,?_,?_,?_⟩
  · intro i
    exact ge_of_tendsto' (Hit.limit hn (grant G) hh i) fun n =>
      (byTime_mono hn (grant G) i (Nat.zero_le n))
  · funext i
    rw [row]
    exact fixed_point hn (grant G) hh i
  · intro v hv hw i
    apply least hn v hv _ i
    intro x
    rw [← row]
    exact hw x
  · intro x
    rw [recover,hit_path hn (grant G) hh]
    apply exists_congr
    intro y
    by_cases hy : y ∈ G <;> simp [award,hy]

end Recovery
end RenewableSelfRevision.Counting

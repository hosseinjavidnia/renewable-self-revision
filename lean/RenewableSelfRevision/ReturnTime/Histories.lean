import RenewableSelfRevision.ReturnTime.Silence
noncomputable section
namespace RenewableSelfRevision.ReturnTime
open MeasureTheory Set Filter Topology
open scoped ENNReal Classical
variable {S Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {K Z : Rows S} {X : ℕ → Ω → S} {A : ℕ → Set Ω}

def clear (A : ℕ → Set Ω) (n k : ℕ) := {w | ∀ m < k, w ∉ A (n+m)}

structure Observations (μ : Measure Ω) (X : ℕ → Ω → S) (A : ℕ → Set Ω) (Z : Rows S) : Prop where
  state : ∀ n i, MeasurableSet {w | X n w = i}
  event : ∀ n, MeasurableSet (A n)
  step : ∀ n k i j,
    μ ((clear A n (k+1) ∩ {w | X (n+k+1) w = j}) ∩ {w | X (n+k) w = i}) =
      μ (clear A n k ∩ {w | X (n+k) w = i}) * Z i j

namespace Observations
variable [Countable S] (O : Observations μ X A Z)
include O

omit [Countable S] in
theorem clear_set (n k : ℕ) : MeasurableSet (clear A n k) := by
  rw [clear,show {w | ∀ m < k, w ∉ A (n+m)} = ⋂ m, ⋂ _ : m < k, (A (n+m))ᶜ by ext; simp]
  exact MeasurableSet.iInter fun m => MeasurableSet.iInter fun _ => (O.event (n+m)).compl

theorem partition (n : ℕ) {B : Set Ω} (hb : MeasurableSet B) :
    μ B = ∑' i, μ (B ∩ {w | X n w = i}) := by
  have he : B = ⋃ i, (B ∩ {w | X n w = i}) := by ext w; simp
  conv_lhs => rw [he]
  refine measure_iUnion ?_ (fun i => hb.inter (O.state n i))
  intro i j h
  exact disjoint_left.mpr fun w hi hj => h (Eq.trans (Eq.symm hi.2) hj.2)

theorem shift (n k : ℕ) (g : Mass S) :
    dot (fun j => μ (clear A n (k+1) ∩ {w | X (n+(k+1)) w=j})) g =
    dot (fun i => μ (clear A n k ∩ {w | X (n+k) w=i})) (act Z g) := by
  rw [←flip]
  apply congrArg (fun u => dot u g)
  ext j
  rw [←Nat.add_assoc,O.partition (n+k) ((O.clear_set n (k+1)).inter (O.state _ _))]
  simp only [O.step,send]

theorem start (n k : ℕ) (g : Mass S) :
    dot (fun j => μ (clear A n k ∩ {w | X (n+k) w=j})) g =
    dot (fun i => μ {w | X n w=i}) ((act Z)^[k] g) := by
  induction k generalizing g with
  | zero => simp [clear]
  | succ k ih => rw [O.shift,ih,Function.iterate_succ_apply]

theorem prob (n k : ℕ) :
    μ (clear A n k) = dot (fun i => μ {w | X n w=i}) (quiet Z k) := by
  have h : quiet Z k = (act Z)^[k] 1 := by
    induction k with
    | zero => rfl
    | succ k ih => rw [quiet,ih,Function.iterate_succ_apply']
  rw [h,←O.start]
  simpa [dot] using O.partition (n+k) (O.clear_set n k)

theorem infinitely [IsFiniteMeasure μ] {π : Mass S} (hp : ∑' i, π i = 1) (hx : ∀ i, 0 < π i)
    (hs : send π K = π) (hk : ∀ i j, 0 < K i j) (hr : ∀ i, ∑' j, K i j = 1)
    (hl : Z ≤ K) {x y : S} (ha : Z x y < K x y) :
    ∀ᵐ w ∂μ, ∀ n : ℕ, ∃ m : ℕ, w ∈ A (n+m) := by
  rw [ae_all_iff]
  intro n
  rw [ae_iff]
  have hv : (∑' i, μ {w | X n w=i}) < ⊤ := by
    have hh := O.partition n MeasurableSet.univ
    simp only [univ_inter] at hh
    exact hh.symm.trans_lt (measure_lt_top μ _)
  have he := vanish hp hx hs hk hr hl ha hv
  apply le_antisymm _ (zero_le _)
  apply ge_of_tendsto' he
  intro k
  rw [←O.prob n k]
  apply measure_mono
  intro w hw m _
  exact fun h => hw ⟨m,h⟩

end Observations
end RenewableSelfRevision.ReturnTime

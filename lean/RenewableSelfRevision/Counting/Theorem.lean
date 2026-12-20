import RenewableSelfRevision.Counting.Jumps
import RenewableSelfRevision.Counting.Recur
import RenewableSelfRevision.Counting.Policy
import RenewableSelfRevision.Counting.Recovery
import RenewableSelfRevision.Counting.Unused
import RenewableSelfRevision.Counting.Layouts

/-! Deadlines through indefinite continuation. Clock counting uses an
absorbing first counted endpoint. The actual restart state at that endpoint
includes the inherited stock and records. -/
noncomputable section
namespace RenewableSelfRevision.Counting
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal Classical
variable {Ω : Type*} {S : Type} [MeasurableSpace Ω] [MeasurableSpace S]
  {μ : Measure Ω} {k : Kernel S S} {X : ℕ → Ω → S} {alive : ℕ → Set Ω}
open Matrix Renewal
variable [Fintype S] [MeasurableSingletonClass S] {M : Matrix S S ℝ} {u : S → ℝ}
open scoped Matrix.Norms.Operator
variable {A : Type*} [Fintype A] {Q : Matrix A A ℝ} {B : Matrix A S ℝ}
  {L : Matrix S A ℝ} {t : ℝ}

theorem finite_return (hQ : Arrival Q B) (hL : Paid L) (ht : 0 ≤ t)
    (h : Restart μ (fun _ => k) X alive)
    (hu : ∀ i, 0 ≤ u i)
    (hν : ∀ i, (μ.map (X 0)) {i} = ENNReal.ofReal (u i))
    (hk : ∀ i j, k i {j} = ENNReal.ofReal (returnLaw Q B L t i j)) :
    let R := L * ∫ s in (0:ℝ)..t, Predictor.flow Q s * B
    Predictor.Subkernel R ∧
    (∀ n : ℕ, μ {ω | (n:ℝ≥0∞) ≤ number alive ω} = ENNReal.ofReal (finish u (R^n))) ∧
    (spectralRadius ℂ (R.map Complex.ofReal) < 1 →
      (∫⁻ ω, number alive ω ∂μ) = ENNReal.ofReal (finish u (R * (1-R)⁻¹))) := by
  dsimp only
  rw [← by_deadline Q B L ht]
  have hr := hQ.returns hL ht
  refine ⟨hr,?_,mean h hr.nn hu hk hν⟩
  intro n
  rw [h.tail]
  exact finite_product hr.nn hu hk hν n

theorem infinitely_many [IsProbabilityMeasure μ] {C : Set S}
    {N : Matrix S S ℝ} {l : Kernel S S} {change : ℕ → Set Ω}
    (p : Class M C) (h : Observed μ X (fun _ => univ) k M u)
    (hu : ∀ i, i ∉ C → u i = 0)
    (hn : ∀ i j, 0 ≤ N i j) (hle : ∀ i j, N i j ≤ M i j)
    (hl : ∀ i j, l i {j} = ENNReal.ofReal (N i j))
    (hN : ∀ n : ℕ, Restart μ (fun _ => l) (fun j => X (n+j)) (quiet change n)) :
    (∀ᵐ ω ∂μ, ∀ n : ℕ, ∃ j, ω ∈ change (n+j)) ↔
      ∃ i ∈ C, ∃ j, 0 < M i j - N i j := by
  simp only [sub_pos]
  apply recurring (X:=X) (l:=l) p h.nn h.cap hle hu
  intro n
  refine ⟨hN n,hn,smaller_row h.cap hle,hl,vec_nn M u h.nn h.pos n,?_⟩
  intro i
  have he := atom_step h.nn h.pos h.atom h.init n i
  rw [← h.start.endpoints,endLaw,Measure.restrict_univ] at he
  exact he

end RenewableSelfRevision.Counting

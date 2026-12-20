import RenewableSelfRevision.HistoricalTransitionAudit.Gates
import Mathlib.Probability.IdentDistrib

noncomputable section
namespace RenewableSelfRevision.HistoricalTransitionAudit.Traffic
open HistoricalDynamics Filter Topology Finset ProbabilityTheory MeasureTheory
open scoped Classical

variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty A] {N : Network S A}

structure Flow (N : Network S A) where
  live : ℕ → S → ℝ
  use : ℕ → S → A → ℝ
  pos : ∀ n i, 0≤live n i
  nn : ∀ n i a, 0≤use n i a
  total : ∀ n i, ∑ a,use n i a=live n i
  move : ∀ n j, live (n+1) j=∑ i,∑ a,use n i a*N.P i a j

namespace Flow

variable (f : Flow N)
def mass (n : ℕ) := ∑ i, f.live n i

theorem upper (n : ℕ) (g : S → ℝ) :
    (∑ j, f.live (n+1) j * g j) ≤ ∑ i,f.live n i * N.B g i := by
  simp_rw [f.move,sum_mul]
  rw [sum_comm]
  refine sum_le_sum fun i _ => ?_
  rw [sum_comm,←f.total,sum_mul]
  simp_rw [mul_assoc,←mul_sum]
  exact sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (N.rowBest g i a) (f.nn _ _ _)

theorem rolls (n r : ℕ) :
    f.mass (n+r) ≤ ∑ i,f.live n i*N.V r i := by
  induction r generalizing n with
  | zero => simp [mass,Network.V]
  | succ r ih =>
    rw [show n+(r+1)=n+1+r by omega]
    exact (ih (n+1)).trans (f.upper n (N.V r))

theorem randomized (x : S) (hx : ∀ g : S → ℝ, (∑ i,f.live 0 i*g i)=g x)
    (n : ℕ) : f.mass n ≤ N.V n x := by
  simpa only [zero_add,hx] using f.rolls 0 n

theorem potential (n : ℕ) :
    (∑ i,f.live n i*N.v i) ≤ ∑ i,f.live 0 i*N.v i := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    refine (f.upper n N.v).trans (le_trans ?_ ih)
    exact sum_le_sum fun i _ => by rw [←N.fixed]

theorem decays (he : ∀ i,N.v i≠1) :
    ∃ r : ℝ,0<r ∧ r<1 ∧ ∀ k,
      f.mass (k*Fintype.card S) ≤ f.mass 0 * r^k := by
  obtain ⟨r,hr,h1,hg⟩ := N.uniformGap le_rfl
  refine ⟨r,hr,h1,?_⟩
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul,pow_succ,←mul_assoc]
    refine (f.rolls _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right ih hr.le))
    rw [mass,sum_mul]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hg _ (he _)) (f.pos _ _)

end Flow

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem marked {X Y G W : Ω → ℝ} (h : IdentDistrib X Y μ μ)
    (hi : Integrable X μ) (hg : Integrable G μ) (hw : Integrable W μ)
    (inc : ∀ᵐ ω ∂μ,Y ω-X ω=G ω-W ω) :
    (∫ ω,G ω ∂μ)=∫ ω,W ω ∂μ := by
  have hh := integral_congr_ae inc
  rw [integral_sub (h.integrable_snd hi) hi,integral_sub hg hw,h.integral_eq,
    sub_self] at hh
  exact sub_eq_zero.mp hh.symm

end RenewableSelfRevision.HistoricalTransitionAudit.Traffic

import RenewableSelfRevision.Joint.Weights
import RenewableSelfRevision.Perron.Factor

/-! The mark window controls all physical and auxiliary prices. It may
use the max norm even though the covariance calculations use Euclidean
coordinates. No bound on a minimizing price is assumed. -/
noncomputable section
namespace RenewableSelfRevision.Joint
open Markov Markov.Law Coefficient Lower Filter Topology Real
open scoped Classical InnerProductSpace
variable {S A Z E V : Type*} [Fintype S] [Fintype A] [Nonempty S] [Fintype Z]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (Q : Law Z A) (Y : Z → A → E) (P : E →L[ℝ] V)
  (M : Perron.Block S A) (f : Z → S) (J : S → A → V) (t : V →L[ℝ] ℝ) (r : V)
  (service : ℝ → Z → List A → Prop) (size : V → ℝ)
  {K : ℝ}

structure Gauge (size : V → ℝ) (K : ℝ) : Prop where
  pos : 0 < K
  small : ∀ v, size v ≤ ‖v‖
  large : ∀ v, ‖v‖ ≤ K*size v

def counted (B ε : ℝ) (i : Z) (w : List A) :=
  service B i w ∧ size (P (Q.accumulated Y i w)) ≤ w.length*ε

omit [Fintype Z] in
theorem tolerance : Upper.Tolerance (counted Q Y P service size) := by
  intro _ _ _ _ h _ w hf
  exact ⟨hf.1,hf.2.trans (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg w.length))⟩

omit [Fintype Z] in
theorem priced (hg : Gauge size K) (z : V →L[ℝ] ℝ) {B ε : ℝ} {i : Z} {w : List A}
    (h : counted Q Y P service size B ε i w) :
    |z (P (Q.accumulated Y i w))| ≤ ‖z‖*K*ε*w.length := by
  rw [← Real.norm_eq_abs]
  exact ((z.le_opNorm _).trans (mul_le_mul_of_nonneg_left
    ((hg.large _).trans (mul_le_mul_of_nonneg_left h.2 hg.pos.le)) (norm_nonneg _))).trans_eq
    (by ring)

omit [Fintype Z] in
theorem all_prices (hg : Gauge size K) (z : V) :
    ∃ d, Upper.Current Q Y (priceMap P z) (counted Q Y P service size) d :=
  ⟨‖innerSL ℝ z‖*K,fun _ _ _ _ _ _ _ h => (abs_le.mp (priced Q Y P service size hg (innerSL ℝ z) h)).1⟩

theorem bounded_weights (h : lift Q Y P M f J t r) (hg : Gauge size K) :
    ∃ c, Upper.Factor Q (physical M f) (counted Q Y P service size)
        (basePrice M J t r) (‖t‖*K) c ∧
      normalization Q (physical M f) (counted Q Y P service size)
        (basePrice M J t r) (‖t‖*K) c := by
  obtain ⟨U,_,hu⟩ := finite_bound (logVector M f J t)
  refine ⟨2*U,?_,?_⟩ <;> intro B ε _ _ i w hw <;>
    rw [path_weight Q Y P M f J t r h] <;>
    apply mul_le_mul_of_nonneg_right _ (Q.weightPath_nn _ _) <;>
    apply exp_le_exp.mpr <;>
    linarith only [abs_le.mp (priced Q Y P service size hg t hw),abs_le.mp (hu i),
      abs_le.mp (hu (Q.last i w))]

end RenewableSelfRevision.Joint

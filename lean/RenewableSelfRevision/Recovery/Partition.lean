import RenewableSelfRevision.Recovery.Observation
import RenewableSelfRevision.Learning.Selection
noncomputable section
namespace RenewableSelfRevision.Recovery
open Filter Set Topology Real RenewableSelfRevision.Learning RenewableSelfRevision.Formation
open scoped RealInnerProductSpace Classical

variable {i : Plant} {C p ε : ℝ}

open MeasureTheory ProbabilityTheory RenewableSelfRevision.Response RenewableSelfRevision.Response.Assay
variable {Ω : Type*} {m : MeasurableSpace Ω}
    {μ : Measure Ω} {F : Filtration ℕ m}
    {α τ : ℝ} {n : ℕ}

namespace Leaf
open RenewableSelfRevision.Predictor
variable {S J : Type} [Fintype S] [Fintype J]

def part (q : S → ℝ) (port : S → Option Bool) (stage : S → J)
    (y : Bool) (j : J) (v : S → ℝ) :=
  ∑ x, if port x = some y ∧ stage x = j then q x * v x else 0

def raw (q : S → ℝ) (port : S → Option Bool) (y : Bool) (v : S → ℝ) :=
  ∑ x, if port x = some y then q x * v x else 0

theorem collect (q : S → ℝ) (port : S → Option Bool) (stage : S → J) (y : Bool)
    (v : S → ℝ) : ∑ j, part q port stage y j v = raw q port y v := by
  unfold part raw
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => by by_cases h : port x = some y <;>simp [h]

theorem cases (q : S → ℝ) (port : S → Option Bool) (stage : S → J) (y : Bool)
    (v : S → ℝ) (p : S → ℝ) :
    let score := fun x => p x * v x + (1-p x)*(-1)
    raw q port y score / raw q port y 1 =
    (∑ j, part q port stage y j score)/(∑ j, part q port stage y j 1) := by
  dsimp only
  rw [collect,collect]

theorem missed_read (q : S → ℝ) (port : S → Option Bool) (y : Bool)
    (v w : S → ℝ) (hq : ∀ i, 0 ≤ q i) (hv : ∀ i, |v i| ≤ 1) (hw : ∀ i, |w i| ≤ 1)
    (bad : Set S) (he : ∀ i ∉ bad, v i = w i) :
    |raw q port y v - raw q port y w| ≤
      2 * ∑ i, if i ∈ bad ∧ port i = some y then q i else 0 := by
  rw [raw,raw,←Finset.sum_sub_distrib,Finset.mul_sum]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  apply Finset.sum_le_sum
  intro i _
  by_cases hh : i ∈ bad
  · by_cases hy : port i = some y
    · simp only [hh,hy,ite_true,true_and,←mul_sub,abs_mul,abs_of_nonneg (hq i)]
      rw [mul_comm (2:ℝ)]
      exact mul_le_mul_of_nonneg_left ((abs_sub ..).trans
        ((add_le_add (hv i) (hw i)).trans_eq (by norm_num))) (hq i)
    simp [hy]
  simp [hh,he i hh]

theorem check_ratio {b ξ D N d a : ℝ} (hd : b < D) (hx : ξ < b)
    (hn : |N| ≤ D) (hp : |d-D| ≤ ξ) (hu : |a-N| ≤ ξ) :
    0 < d ∧ |a/d-N/D| ≤ 2*ξ/(b-ξ) := by
  have he := (abs_nonneg _).trans hp
  have hh : b-ξ < d := by linarith [(abs_le.mp hp).1]
  have hw : 0 < D := by linarith
  have hz : 0 < d := by linarith
  refine ⟨hz,?_⟩
  have hm : |D-d| ≤ ξ := by rwa [abs_sub_comm]
  rw [show a/d-N/D = ((a-N)*D+N*(D-d))/(d*D) by field_simp;ring,
    abs_div,abs_of_pos (mul_pos hz hw)]
  refine le_trans ?_ (div_le_div_of_nonneg_left (by positivity)
    (sub_pos.mpr hx) hh.le)
  rw [div_le_div_iff₀ (by positivity) hz]
  have hs : |(a-N)*D+N*(D-d)| ≤ ξ*D+D*ξ := (abs_add_le ((a-N)*D) (N*(D-d))).trans (by
    rw [abs_mul,abs_mul,abs_of_pos hw]
    exact add_le_add (mul_le_mul_of_nonneg_right hu hw.le)
      (mul_le_mul hn hm (abs_nonneg _) hw.le))
  exact (mul_le_mul_of_nonneg_right hs hz.le).trans_eq (by ring)

end Leaf
end RenewableSelfRevision.Recovery

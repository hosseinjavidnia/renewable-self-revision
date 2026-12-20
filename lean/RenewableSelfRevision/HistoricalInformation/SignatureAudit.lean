import RenewableSelfRevision.HistoricalInformation.Signature

noncomputable section
namespace RenewableSelfRevision.HistoricalInformation
open Real MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal Classical ProbabilityTheory

variable {X J : Type*} [Nonempty J]

theorem clipped (D : J → Contrast X) (x y : X)
    (hb : BddAbove (range (fun j => (D j).d x y))) :
    (highest D).d x y = min 1 (⨆ j,(D j).d x y) := by
  refine le_antisymm (le_min (highest_le D x y)
    (ciSup_le fun j => (min_le_right _ _).trans (le_ciSup hb j))) ?_
  rcases le_total 1 ((highest D).d x y) with h|h
  · exact min_le_of_left_le h
  rcases h.eq_or_lt with he|he
  · exact min_le_of_left_le he.ge
  refine min_le_of_right_le (ciSup_le fun j => ?_)
  exact (min_le_iff.mp (le_peak D x y j)).resolve_left he.not_ge

variable {I : ℕ → Type*} [∀ n,Nonempty (I n)] (D : ∀ n,I n → Contrast X)

theorem detected (x y : X) (n : ℕ) (j : I n) :
    coefficient n*min 1 ((D n j).d x y) ≤ (signature D).d x y :=
  (mul_le_mul_of_nonneg_left (le_peak (D n) x y j) (coefficient_pos n).le).trans
    ((sums D x y).le_tsum n (fun i _ =>
      mul_nonneg (coefficient_pos i).le ((highest (D i)).nn x y)))

theorem null_iff (x y : X) :
    (signature D).d x y = 0 ↔ ∀ n j,(D n j).d x y = 0 := by
  constructor
  · intro h n j
    have hh := detected D x y n j
    rw [h] at hh
    refine le_antisymm (le_of_not_gt (fun he => ?_)) ((D n j).nn _ _)
    exact hh.not_gt (mul_pos (coefficient_pos _) (lt_min zero_lt_one he))
  · intro h
    have hh := linear D (r:=0) (x:=x) (y:=y) (by simp [h])
    simpa using le_antisymm (by simpa using hh : (signature D).d x y ≤ 0) ((signature D).nn x y)

end RenewableSelfRevision.HistoricalInformation

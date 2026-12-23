import RenewableSelfRevision.Paired.Drift
import RenewableSelfRevision.Spill.Project

/-! Identification of the population-weight statistic with the projected
mean spill in the general theorem. The calculation works for any common
two-store readiness region satisfying its geometric hypotheses. -/
noncomputable section
namespace RenewableSelfRevision.Paired
open scoped Classical InnerProductSpace

-- Use the same equality instance as the general theorem on abstract states.
local instance (priority := high) : DecidableEq Unit :=
  fun i j => Classical.propDecidable (i = j)

variable {G : Set (Bool → ℝ)} {γ : ℝ} (hg : Joint.Geometry G γ)

def limitSpills (r : Rule) (hg : Joint.Geometry G γ) : ℝ × ℝ :=
  let s := Spill.spill stockMap G (design r).driver hg
  (s true, s false)

/-- The shortfall has the opposite sign to the centered revision count. -/
theorem projection_formula (r : Rule) :
    Spill.projected stockMap G (design r).driver revision hg =
      project (weights r) (limitSpills r hg) := by
  let L := (design r).driver
  have reg := (Spill.regress stockMap G L hg revision (fitted (weights r))
    (same_resource_drift r)).1
  have hp := Spill.priced stockMap G L revision hg 1
  have hprice : Coefficient.priceMap revision 1 = revision := by
    ext x
    exact mul_one (revision x)
  rw [hprice, reg, fitted, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hp
  let s := Spill.mean stockMap G L hg
  change (weights r).1 * s (store true) + (weights r).2 * s (store false) =
    -(1 * Spill.projected stockMap G L revision hg) at hp
  change Spill.projected stockMap G L revision hg =
    (weights r).1 * (-s (store true)) + (weights r).2 * (-s (store false))
  linarith

end RenewableSelfRevision.Paired

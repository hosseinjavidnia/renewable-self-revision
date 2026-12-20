import RenewableSelfRevision.Sensitivity.Routed

/-! Specializing the vector-valued routed event to a single actual mark.
The general statement keeps all extra readiness checks. -/
set_option autoImplicit false
noncomputable section
namespace RenewableSelfRevision.Sensitivity
open Markov Markov.Law Filter Finset Perron Perron.Block Real Transport
open scoped Topology Classical
variable {S A V : Type*} [Fintype A] [Fintype S] [Nonempty S] [Fintype V]
    (M : Block S A) (J : S → A → Routed.Vec Unit) (o : S) (t : ℝ)

def money (t : ℝ) : Routed.Vec Unit →L[ℝ] ℝ := t • EuclideanSpace.proj ()
def coordinate (i : S) (a : A) := J i a ()

omit [Fintype S] [Nonempty S] in
theorem biased_scalar : Joint.biased M J (money t) = M.tilt (coordinate J) t := by
  simp [Joint.biased,money,coordinate,tilt]

theorem current_scalar :
    Routed.current M J (money t) o () = current M (coordinate J) t := by
  rw [← rate_eq M (coordinate J) o t,rate,←biased_scalar]
  exact (Joint.projected_mean _ J (EuclideanSpace.proj ()) o).symm

theorem scalar_comparison (R : Routes (Routed.law M J (money t)) V) :
    Comparison M o R (window M (coordinate J) o (current M (coordinate J) t))
      (Joint.basePrice M J (money t) (Routed.current M J (money t) o)) := by
  have hh := two_sided (V := V) M (coordinate J) o t
  rw [← biased_scalar] at hh
  have he : Joint.basePrice M J (money t) (Routed.current M J (money t) o) =
      M.pressure (coordinate J) t - t * current M (coordinate J) t := by
    change log _ - t * Routed.current M J (money t) o () = _
    rw [current_scalar,pressure,biased_scalar]
  rw [he]
  exact hh R

theorem scalar_total (w : List A) :
    (Routed.law M J (money t)).accumulated J o w () = total M (coordinate J) o w := by
  induction w generalizing o with
  | nil => rfl
  | cons a w ih => exact congrArg (J o a () + ·) (ih (M.dest o a))

variable (R : Routes (Routed.law M J (money t)) V)

theorem scalar_event (check : Routed.Observations R o)
    (test : ℝ → Set (Routed.State R o)) (B ε : ℝ) (w : List A) :
    Routed.event M J (money t) R o check test B ε (R.start o) w ↔
      Routed.service R o check test B (R.start o) w ∧
        window M (coordinate J) o (current M (coordinate J) t) ε w := by
  have hs (x : Routed.Vec Unit) : Routed.currentSize x = |x ()| := by
    rw [Routed.currentSize]
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr ?_) ?_
    · intro u
      cases u
      exact (Real.norm_eq_abs _).le
    · rw [← Real.norm_eq_abs]
      exact norm_le_pi_norm ((EuclideanSpace.equiv Unit ℝ) x) ()
  rw [Routed.event,hs,window]
  change _ ∧ |(Routed.law M J (money t)).accumulated J o w () -
    w.length • (Routed.current M J (money t) o ())| ≤ _ ↔ _
  rw [scalar_total,current_scalar,nsmul_eq_mul]

theorem scalar_mass (check : Routed.Observations R o) {B : ℝ} (hb : 0 < B) (ε : ℝ) (n : ℕ) :
    Upper.mass (Joint.physical M (R.mode o)) (R.start o)
      (Routed.event M J (money t) R o check (fun _ => Set.univ) B ε (R.start o)) n =
    M.mass o (fun w => full o R B w ∧
      window M (coordinate J) o (current M (coordinate J) t) ε w) n := by
  have hin (x : Routed.State R o) : inRegion Set.univ B x :=
    ⟨fun i => x i / B,Set.mem_univ _,fun j => (mul_div_cancel₀ _ hb.ne').symm⟩
  have ho (w : List A) : Routed.observed R o check Set.univ B (R.start o) w :=
    ⟨fun _ _ _ => hin _,fun _ _ _ _ _ _ => hin _⟩
  rw [Upper.mass,mass,sum_filter]
  refine sum_congr rfl fun w _ => ?_
  simp only [scalar_event,Routed.service,ho,and_true]
  congr 1

end RenewableSelfRevision.Sensitivity

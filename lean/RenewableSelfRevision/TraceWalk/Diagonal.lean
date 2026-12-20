import RenewableSelfRevision.TraceWalk.Driver
import RenewableSelfRevision.Wiener.Translation

/-! A diagonal Gaussian covariance determines the full path measure.
The formulas are independent of the chosen driver dimension. -/
noncomputable section
namespace RenewableSelfRevision.TraceWalk
open scoped Classical
variable {ι : Type*} [Fintype ι] (v m : ι → ℝ) (G : Set (ι → ℝ)) (B : ℝ)
open MeasureTheory Wiener
variable {κ J : Type*} [Fintype κ] [Fintype J] [DecidableEq κ] [DecidableEq J]
  (D : (κ → ℝ) →L[ℝ] (ι → ℝ)) (L : (J → ℝ) →L[ℝ] (ι → ℝ))

def Diagonal := ∀ (g : (ι → ℝ) →L[ℝ] ℝ) i, drift D g i = v i * g (Pi.single i 1)

omit [Fintype κ] in
theorem diagonal_iff :
    Diagonal v D ↔ ∀ i j, drift D (ContinuousLinearMap.proj i) j =
      v j * (Pi.single j (1:ℝ) : ι → ℝ) i := by
  constructor
  · intro hd i j
    exact hd _ _
  · intro h g j
    have e : g = ∑ i, g (Pi.single i 1) • ContinuousLinearMap.proj i := by
      ext x
      rw [ContinuousLinearMap.sum_apply]
      simp only [ContinuousLinearMap.smul_apply,ContinuousLinearMap.proj_apply,smul_eq_mul]
      simp_rw [mul_comm (g _) _,← smul_eq_mul,← g.map_smul,← Pi.single_smul,
        smul_eq_mul,mul_one,← map_sum,Finset.univ_sum_single]
    have h' : drift D g = ∑ i, g (Pi.single i 1) • drift D (ContinuousLinearMap.proj i) := by
      conv_lhs => rw [e]
      unfold drift
      simp only [← map_smul,← map_sum]
      congr 1
      ext i
      simp [ContinuousLinearMap.sum_apply,Finset.sum_apply]
    rw [h',Finset.sum_apply]
    simp [h,Pi.single_apply,mul_comm]

theorem diagonal_energy (h : Diagonal v D) (g : (ι → ℝ) →L[ℝ] ℝ) :
    (energy D g : ℝ) = g (fun i => v i * g (Pi.single i 1)) := by
  rw [← funext (h g),drift_eval,energy_real]
  simp_rw [sq]

omit [Fintype κ] in
theorem rate_drift (h : Diagonal v D) (hv : ∀ i, 0 < v i) : drift D (rate v m) = m := by
  funext i
  rw [h,rate_unit,mul_div_cancel₀ _ (hv i).ne']

theorem rate_energy (h : Diagonal v D) (hv : ∀ i, 0 < v i) :
    (energy D (rate v m) : ℝ) = ∑ i, m i ^2 / v i := by
  rw [diagonal_energy v D h,← funext (h _),rate_drift v m D h hv,rate_apply]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem same_law (h : Diagonal v D) (h' : Diagonal v L) : law D = law L := by
  have he (t) : stepLaw D t = stepLaw L t := by
    apply Measure.ext_of_charFunDual
    funext g
    rw [step_char,step_char,diagonal_energy v D h,diagonal_energy v L h']
  refine RenewableSelfRevision.Levy.ext_paths_finset (agree_finite (starts_zero D) (starts_zero L) ?_)
  intro t ht n
  rw [(joint_law D ht n).map_eq,(joint_law L ht n).map_eq]
  simp_rw [he]

theorem same_window (h : Diagonal v D) (h' : Diagonal v L) (T : ℝ) :
    window D T = window L T := by
  rw [window,window,same_law v D L h h']

end RenewableSelfRevision.TraceWalk

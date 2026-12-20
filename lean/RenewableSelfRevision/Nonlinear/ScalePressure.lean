import RenewableSelfRevision.Nonlinear.Dilation

/-! Scale exposure together with the time and space variables. At zero
price the sign of the pressure is the opposite of the survival loss. -/
noncomputable section
namespace RenewableSelfRevision.Nonlinear
open Wiener Set Real
open scoped NNReal Classical
variable {κ ι E : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K : ℝ≥0} {b : (κ → ℝ) → (κ → ℝ)} {G : Set (κ → ℝ)}
  (L : (ι → ℝ) →L[ℝ] E) (X : E →L[ℝ] (κ → ℝ)) {T a : ℝ}

omit [Fintype ι] in
theorem scalar_drift (g : E →L[ℝ] ℝ) (r : ℝ) :
    drift L (r • g) = r • drift L g := by
  rw [drift,drift,←map_smul]
  rfl

theorem scalar_energy (g : E →L[ℝ] ℝ) (r : ℝ) :
    (energy L (r • g):ℝ) = r^2*(energy L g:ℝ) := by
  simp [energy_real,Finset.mul_sum,mul_pow]

omit [Fintype κ] in
theorem scaled_plus (a : ℝ) (m : κ → ℝ) :
    scaled a (plus b m) = plus (scaled a b) (a • m) := by
  ext x j
  simp [scaled,plus,mul_add]

variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
  (ha : 0 < a) (hs : Function.Surjective (X.comp L)) (hb : LipschitzWith K b)
  (ho : Ordered b) (hg : Domain G)
include ha hb

theorem mass_scale (hG : IsClosed G) (ht : 0 ≤ T) (g : E →L[ℝ] ℝ) :
    mass L X b (Upper.dilate a G) g (a^2*T) = mass L X (scaled a b) G (a • g) T := by
  rw [mass_identity L X hb (Upper.dilate_closed hG) (mul_nonneg (sq_nonneg _) ht),
    mass_identity L X (scaled_lip a hb) hG ht,scalar_drift,scalar_energy,map_smul,
    prob_scale _ ha (plus_lipschitz hb _) hG,scaled_plus]
  congr 3
  ring

include hs ho hg

theorem pressure_scale (g : E →L[ℝ] ℝ) :
    pressure L X b (Upper.dilate a G) g = pressure L X (scaled a b) G (a • g) / a^2 := by
  rw [pressure_identity L X hs hb ho (hg.dilate ha),
    pressure_identity L X hs (scaled_lip a hb) (scaled_ordered ha hb ho) hg,
    loss_scale _ ha hs (plus_lipschitz hb _) (ordered_plus hb ho _) hg,
    scalar_drift,scalar_energy,map_smul,scaled_plus]
  field_simp

omit ha in
theorem pressure_zero : pressure L X b G 0 = -loss (X.comp L) b G := by
  rw [pressure_identity L X hs hb ho hg]
  simp [energy_real,drift,← Pi.zero_def,show plus b 0 = b from funext fun _ => add_zero _]

omit ha in
theorem zero_negative (j : κ) : pressure L X b G 0 < 0 := by
  rw [pressure_zero L X hs hb ho hg]
  exact neg_neg_of_pos (loss_pos _ hs hb ho hg j)

end RenewableSelfRevision.Nonlinear

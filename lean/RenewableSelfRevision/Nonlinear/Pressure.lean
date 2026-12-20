import RenewableSelfRevision.Nonlinear.Loss

/-! Identification of the weighted pressure. Only the stock projection
must have full rank. Mark directions may be singular, even completely
determined by the stock increments. -/
noncomputable section
namespace RenewableSelfRevision.Nonlinear
open Wiener Set Real MeasureTheory Filter Topology
open scoped NNReal Classical
variable {κ ι E : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
  {K : ℝ≥0} {b : (κ → ℝ) → (κ → ℝ)} {G : Set (κ → ℝ)}
  (L : (ι → ℝ) →L[ℝ] E) (X : E →L[ℝ] (κ → ℝ)) {T : ℝ}
  (hs : Function.Surjective (X.comp L)) (hb : LipschitzWith K b)
  (ho : Ordered b) (hg : Domain G) (g : E →L[ℝ] ℝ)
include hs hb hg

theorem mass_pos (ht : 0 ≤ T) : 0 < mass L X b G g T := by
  rw [mass_identity L X hb hg.compact.isClosed ht]
  exact mul_pos (exp_pos _) (prob_pos _ hs (plus_lipschitz hb _) hg ht)

theorem log_mass (ht : 0 < T) :
    log (mass L X b G g T)/T = (energy L g:ℝ)/2 -
      (-log (prob (X.comp L) (plus b (X (drift L g))) G T)/T) := by
  rw [mass_identity L X hb hg.compact.isClosed ht.le,
    log_mul (exp_pos _).ne' (prob_pos _ hs (plus_lipschitz hb _) hg ht.le).ne',log_exp]
  field_simp
  ring

include ho

theorem pressure_identity :
    pressure L X b G g = (energy L g:ℝ)/2 - loss (X.comp L) (plus b (X (drift L g))) G := by
  obtain ⟨hl,ht⟩ := loss_spec _ hs (plus_lipschitz hb (X (drift L g))) (ordered_plus hb ho _) hg
  apply ciInf_eq_of_forall_ge_of_forall_gt_exists_lt
  · intro s
    rw [log_mass L X hs hb hg g s.property]
    exact sub_le_sub_left (hl _ s.property) _
  · intro r hr
    obtain ⟨s,h1,h2⟩ := (((ht.const_sub _).eventually_lt_const hr).and
      (eventually_gt_atTop (0:ℝ))).exists
    exact ⟨⟨s,h2⟩,(log_mass L X hs hb hg g h2).trans_lt h1⟩

theorem pressure_limit :
    Tendsto (fun T => log (mass L X b G g T)/T) atTop (𝓝 (pressure L X b G g)) := by
  rw [pressure_identity L X hs hb ho hg]
  refine Tendsto.congr' ?_ ((loss_limit _ hs (plus_lipschitz hb _)
    (ordered_plus hb ho _) hg).const_sub _)
  filter_upwards [eventually_gt_atTop (0:ℝ)] with T ht
  exact (log_mass L X hs hb hg g ht).symm

theorem pressure_le (ht : 0 < T) :
    pressure L X b G g ≤ log (mass L X b G g T)/T := by
  rw [pressure_identity L X hs hb ho hg,log_mass L X hs hb hg g ht]
  exact sub_le_sub_left ((loss_spec _ hs (plus_lipschitz hb _)
    (ordered_plus hb ho _) hg).1 T ht) _

theorem pressure_bound (ht : 0 < T) :
    exp (T * pressure L X b G g) ≤ mass L X b G g T := by
  rw [← log_le_log_iff (exp_pos _) (mass_pos L X hs hb hg g ht.le),log_exp,mul_comm]
  exact (le_div_iff₀ ht).mp (pressure_le L X hs hb ho hg g ht)

end RenewableSelfRevision.Nonlinear

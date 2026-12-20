import RenewableSelfRevision.JumpAudit.Path
noncomputable section
namespace RenewableSelfRevision.JumpAudit
open HistoricalDynamics MeasureTheory Set Filter Topology
open scoped ENNReal Classical
open Real
variable {X : Type*} {q : X → X → ℝ} {a : X → ℝ}
    {B D : Set X} {x y : X} {r : List ℝ} {u T : ℝ} {P : X → ℝ → ℝ}

theorem Race.part (h : Race q a B D P) (hb : x ∉ B) (hd : x ∉ D)
    (ht : 0 ≤ T) (y : X) :
    (∫ s in (0:ℝ)..T, exp (-(a x)*(T-s)) * q x y * P y s) ≤ P x T := by
  have he := h.first _ hb hd _ ht
  rw [←he.tsum_eq]
  exact he.summable.le_tsum y (fun j _ => intervalIntegral.integral_nonneg ht
    (fun s _ => mul_nonneg (mul_nonneg (exp_pos _).le (h.rate _ _)) (h.nn j s)))

theorem Race.lower (h : Race q a B D P) (hr : Route q a B D u x r)
    (hu : 0 ≤ u) (ht : 0 ≤ T) :
    exp (-u*T)*simplex r.length T*r.prod ≤ P x T := by
  induction hr generalizing T with
  | endAt h' =>
    rw [h.target _ h' _ ht]
    simpa [simplex] using (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hu) ht))
  | @next x y r hb hd hp ha _ ih =>
    refine le_trans ?_ (h.part hb hd ht y)
    rw [List.length_cons,List.prod_cons,simplex,← intervalIntegral.integral_const_mul,
      ←intervalIntegral.integral_mul_const]
    apply intervalIntegral.integral_mono_on ht
    · simp_rw [simplexVolume]
      exact (by fun_prop : Continuous (fun t : ℝ =>
        exp (-u*T)*(t^r.length/r.length.factorial)*(q x y * r.prod))).intervalIntegrable _ _
    · exact (h.cdf y).intervalIntegrable.continuousOn_mul (by fun_prop)
    intro s hs
    have hh := mul_le_mul_of_nonneg_left (ih hs.1)
      (mul_nonneg (exp_pos (-u*(T-s))).le hp.le)
    have hg := mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg ha) (sub_nonneg.mpr hs.2))) hp.le
    rw [mul_comm (q x y),mul_comm (q x y)] at hg
    refine le_trans (le_trans ?_ hh)
      (mul_le_mul_of_nonneg_right hg (h.nn y s))
    apply le_of_eq
    rw [show -u*T = -u*(T-s)+ -u*s by ring,exp_add]
    ring

theorem reached_positive (h : Race q a B D P) (hx : x ∉ D)
    (hy : y ∈ B) (hw : y ∈ ⋃ n, closureAt q D x n)
    (ht : 0 < T) : 0 < P x T := by
  obtain ⟨r,u,hu,hr⟩ := found hx hy hw a
  refine lt_of_lt_of_le ?_ (h.lower hr hu ht.le)
  rw [simplexVolume]
  exact mul_pos (mul_pos (exp_pos _) (by positivity)) hr.pos
end RenewableSelfRevision.JumpAudit

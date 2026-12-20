import RenewableSelfRevision.FluidAudit.Envelope
noncomputable section
namespace RenewableSelfRevision.FluidAudit
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped Classical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} [Fintype ι] {L T δ a : ℝ} {Y X : ℝ → E} {F : ℝ → E → E}

def error (X Y : ℝ → E) (t : ℝ) := ‖X t - Y t‖
def weight (w : ι → E) := ∑ i, ‖w i‖
def lost (w : ι → E) (N : ι → ℝ → ℕ) (n : ℕ) (u : ι → ℝ) :=
  ∑ i, (((N i (n*u i):ℝ)/n - u i) • w i)
def count (w : ι → E) (N : ι → ℝ → ℕ) (n : ℕ) (u : ι → ℝ) :=
  ∑ i, (((N i (n*u i):ℝ)/n) • w i)

theorem split (w : ι → E) (N : ι → ℝ → ℕ) (n : ℕ) (u : ι → ℝ) :
    count w N n u = (∑ i, u i • w i) + lost w N n u := by
  simp only [lost,sub_smul,Finset.sum_sub_distrib,count,add_sub_cancel]

theorem noise_bound {w : ι → E} {N : ι → ℝ → ℕ} {n : ℕ} {u : ι → ℝ}
    (hu : ∀ i, |(N i (n*u i):ℝ)/n-u i| ≤ δ) : ‖lost w N n u‖ ≤ δ * weight w := by
  rw [weight,Finset.mul_sum]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => by
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hu i) (norm_nonneg _))

structure Calendar (F : ℝ → E → E) (X Y : ℝ → E) (T L : ℝ) : Prop where
  pressure : ∀ t ∈ Ioo (0:ℝ) T, ‖F t (X t) - F t (Y t)‖ ≤ L*error X Y t
  left : ∀ t ∈ Icc 0 T, IntervalIntegrable (fun s => F s (X s)) volume 0 t
  right : ∀ t ∈ Icc 0 T, IntervalIntegrable (fun s => F s (Y s)) volume 0 t
  integrable : ∀ t ∈ Icc 0 T, IntervalIntegrable (error X Y) volume 0 t
  bound : ∃ D : ℝ, 0 ≤ D ∧ ∀ t ∈ Icc 0 T, error X Y t ≤ D
  limit : ∀ t ∈ Icc 0 T, Y t = Y 0 + ∫ s in (0:ℝ)..t, F s (Y s)

theorem Calendar.estimate (h : Calendar F X Y T L) (hl : 0 ≤ L)
    (ha : 0 ≤ a) (he : ∀ t ∈ Icc 0 T, ‖X t - Y 0 - (∫ s in (0:ℝ)..t, F s (X s))‖ ≤ a) :
    ∀ t ∈ Icc 0 T, error X Y t ≤ value L (2*a) t := by
  obtain ⟨D,hD,hm⟩ := h.bound
  refine bounded hl ha h.integrable ?_ hD hm
  intro t ht
  have hi := (h.left t ht).sub (h.right t ht)
  have hc : ‖(∫ s in (0:ℝ)..t, F s (X s)) - ∫ s in (0:ℝ)..t, F s (Y s)‖ ≤
      L * (∫ s in (0:ℝ)..t, error X Y s) := by
    rw [←intervalIntegral.integral_sub (h.left t ht) (h.right t ht),
      ←intervalIntegral.integral_const_mul]
    refine (intervalIntegral.norm_integral_le_integral_norm ht.1).trans
      (intervalIntegral.integral_mono_on_of_le_Ioo ht.1 hi.norm
        ((h.integrable t ht).const_mul _) ?_)
    exact fun s hs => h.pressure s ⟨hs.1,hs.2.trans_le ht.2⟩
  have ha' := (norm_add_le _ _).trans (add_le_add (he t ht) hc)
  rw [sub_add_sub_cancel] at ha'
  rw [error,h.limit t ht,← sub_sub]
  exact ha'

end RenewableSelfRevision.FluidAudit

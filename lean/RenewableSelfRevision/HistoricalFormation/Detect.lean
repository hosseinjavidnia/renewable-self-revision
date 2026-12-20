import RenewableSelfRevision.Learning.Attainment

noncomputable section
namespace RenewableSelfRevision.HistoricalFormation
open RenewableSelfRevision.Learning MeasureTheory ProbabilityTheory Set Real Finset

variable {Ω I : Type*} {m : MeasurableSpace Ω}
    {μ : Measure Ω} {F : Filtration ℕ m} [IsProbabilityMeasure μ]

def outside (T : Trials μ F) (n r : ℝ) :=
  {ω | ∃ k, retained T k ω = n ∧ n*r ≤ |centeredScore T k ω|}

def radius (a d n : ℝ) := sqrt (2*log (2*d/a)/n)

theorem simultaneous [Fintype I] [Nonempty I] (T : I → Trials μ F)
    {n a : ℝ} (hn : 0 < n) (ha : a ∈ Ioc (0:ℝ) 1) :
    μ.real (⋃ i, outside (T i) n (radius a (Fintype.card I) n)) ≤ a := by
  let d : ℝ := Fintype.card I
  have hd : 1 ≤ d := by unfold d; exact_mod_cast (show 1 ≤ Fintype.card I from Fintype.card_pos)
  have hp := ha.1
  have hl : 0 ≤ log (2*d/a) := log_nonneg ((le_div_iff₀ hp).mpr (by linarith [ha.2]))
  have h0 : 0 < d := by linarith
  have he : exp (n*(radius a d n)^2/2) = 2*d/a := by
    rw [radius,sq_sqrt (by positivity),mul_div_cancel₀ _ hn.ne',mul_div_cancel_left₀ _
      (by norm_num : (2:ℝ) ≠ 0),exp_log (by positivity)]
  apply (measureReal_iUnion_fintype_le _).trans
  apply (sum_le_sum (fun i _ => attained_bound (T i) n (radius a d n)
    (sqrt_nonneg _))).trans
  rw [he,sum_const,card_univ,nsmul_eq_mul]
  change d * (2 / (2*d/a)) ≤ a
  exact le_of_eq (by field_simp)

theorem bias {b n r σ h actual est noise : ℝ}
    (hn : 0 < n) (hh : 0 < h) (hs : 0 ≤ σ) (hc : |noise| ≤ n*r)
    (he : |est - actual - σ*noise/(n*h)| ≤ b) :
    |est - actual| ≤ b + σ/h*r := by
  have h1 : |σ*noise/(n*h)| ≤ σ/h*r := by
    rw [abs_div,abs_of_pos (mul_pos hn hh),abs_mul,abs_of_nonneg hs]
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hc hs) (by positivity)).trans_eq ?_
    field_simp
  rw [abs_le] at he h1 ⊢
  constructor <;> linarith [he.1,he.2,h1.1,h1.2]

end RenewableSelfRevision.HistoricalFormation

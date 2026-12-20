import RenewableSelfRevision.TrialAudit.Trials
import RenewableSelfRevision.HistoricalDynamics.Entrance
noncomputable section
namespace RenewableSelfRevision.TrialAudit
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped Classical

open HistoricalFormation
variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {s p η θ : ℝ} {n : ℕ}

theorem opportunity {A B C : Set Ω} (h : iIndepSet ![A,B,C] μ)
    (ha : μ.real A = s) (hb : μ.real B = p) (hc : μ.real C = p) :
    μ.real (A ∩ B ∩ C) = s * p^2 := by
  have he : A ∩ B ∩ C = ⋂ i, ![A,B,C] i := by
    ext x; simp [Fin.forall_fin_succ,and_assoc]
  rw [he,intersection h]
  simp [Fin.prod_univ_succ,ha,hb,hc,sq]

theorem candidate {A B C D E : Set Ω} (h : iIndepSet ![A,B,C] μ)
    (ha : μ.real A = s) (hb : μ.real B = p) (hc : μ.real C = p)
    (hd : μ.real (A ∩ B ∩ C ∩ D) = μ.real (A ∩ B ∩ C) * θ)
    (he : μ.real (A ∩ B ∩ C ∩ D ∩ E) = μ.real (A ∩ B ∩ C ∩ D) * η) :
    μ.real (A ∩ B ∩ C ∩ D ∩ E) = s * p^2 * η * θ := by
  rw [he,hd,opportunity h ha hb hc]
  ring

theorem finite_scale {s p : ℕ → ℝ} {l : ℝ}
    (h : Tendsto (fun n : ℕ => n*s n * p n^2) atTop (𝓝 l)) (η θ : ℝ) :
    Tendsto (fun n => offered n (s n * p n^2 * η * θ)) atTop (𝓝 (1-exp (-(η*θ*l)))) := by
  refine trial ((h.const_mul (η*θ)).congr (fun n => ?_))
  ring

theorem large_scale {s p : ℕ → ℝ}
    (hu : ∀ n, s n * p n^2 * η * θ ≤ 1) (he : 0 < η*θ)
    (h : Tendsto (fun n : ℕ => n*s n * p n^2) atTop atTop) :
    Tendsto (fun n => offered n (s n * p n^2 * η * θ)) atTop (𝓝 1) := by
  have ht := many (m:=id) hu ((h.const_mul_atTop he).congr (fun n => by dsimp; ring))
  simpa [offered] using ht.const_sub 1

theorem scale_root {s p : ℕ → ℝ} (hs : ∀ n, 0 ≤ s n) {l : ℝ}
    (h : Tendsto (fun n : ℕ => Real.sqrt (n*s n) * p n) atTop (𝓝 l)) :
    Tendsto (fun n : ℕ => n*s n * p n^2) atTop (𝓝 (l^2)) := by
  refine (h.pow 2).congr fun n => ?_
  rw [mul_pow,sq_sqrt (mul_nonneg (Nat.cast_nonneg _) (hs _))]

theorem rare {f s p : ℕ → ℝ} (hs : ∀ n, 0 ≤ s n)
    (h : Tendsto (fun n : ℕ => Real.sqrt (n*s n) * p n) atTop (𝓝 0))
    (hf : ∀ n, 0 ≤ f n) (hu : ∀ n, f n ≤ n*(s n * p n^2)) :
    Tendsto f atTop (𝓝 0) := by
  have ht := scale_root hs h
  simp only [zero_pow (by decide : 2 ≠ 0),mul_assoc] at ht
  exact squeeze_zero hf hu ht

theorem average_race (a d : ℝ) (ha : 0 < a) (hd : 0 ≤ d) :
    Tendsto (Renewal.pulse a d) atTop (𝓝 (a/(a+d))) := by
  have hp := add_pos_of_pos_of_nonneg ha hd
  have hx : Tendsto (fun t => exp (-(a+d)*t)) atTop (𝓝 0) := by
    simp only [neg_mul]
    exact tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hp))
  have hz := (hx.const_sub 1).const_mul (a/(a+d))
  rw [sub_zero,mul_one] at hz
  exact hz.congr fun t => (Renewal.pulse_eq t ha hd).symm

end RenewableSelfRevision.TrialAudit

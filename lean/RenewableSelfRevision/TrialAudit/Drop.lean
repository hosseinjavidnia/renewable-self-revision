import RenewableSelfRevision.TrialAudit.Stages
import RenewableSelfRevision.ReturnTime.Drift
noncomputable section
namespace RenewableSelfRevision.TrialAudit
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped Classical

open scoped ENNReal
def price (r : ℝ) (i : ℕ) := 1-r^i
variable {r a b y z : ℝ} {i j N : ℕ}

theorem point_drop (hr : 0 < r) (hu : r ≤ 1) (hi : i ≤ N)
    (hj : j < i) (h : 2*b*r ≤ a) (ha : a ≤ y)
    (hb : 0 < b) (hz : z ≤ b) :
    z * r^i - y * r^j ≤ -(b*r^N) := by
  have he : r^i ≤ r^j * r := by
    rw [←pow_succ]
    exact pow_le_pow_of_le_one hr.le hu hj
  have hf := pow_le_pow_of_le_one hr.le hu hi
  have hg := mul_le_mul_of_nonneg_right (h.trans ha) (pow_nonneg hr.le j)
  have hk := mul_le_mul_of_nonneg_right hz (pow_nonneg hr.le i)
  nlinarith [mul_le_mul_of_nonneg_left he hb.le,mul_le_mul_of_nonneg_left hf hb.le]

variable {I : Type*} [Fintype I] {Y : I → ℝ} {post : I → ℕ}

theorem driftBound (hr : 0 < r) (hu : r ≤ 1) (hi : i ≤ N)
    (hb : 0 < b) (hz : ∑ l, Y l ≤ b) (hy : ∀ l, 0 ≤ Y l)
    (hl : ∃ l, post l < i ∧ 2*b*r ≤ Y l) :
    (∑ l, Y l * (price r (post l) - price r i)) ≤ -(b*r^N) := by
  obtain ⟨l,hj,he⟩ := hl
  have hd := point_drop hr hu hi hj he le_rfl hb hz
  have hp := Finset.single_le_sum (f:=fun k => Y k * r^(post k))
    (fun k _ => mul_nonneg (hy k) (pow_nonneg hr.le _)) (Finset.mem_univ l)
  have hf (k : I) : Y k * (price r (post k) - price r i) =
      Y k * r^i - Y k * r^(post k) := by unfold price; ring
  simp_rw [hf]
  rw [Finset.sum_sub_distrib,←Finset.sum_mul]
  exact (sub_le_sub_left hp _).trans hd

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {τ : Ω → ℝ≥0∞}
open ReturnTime

theorem absorption (hm : Measurable τ) (hr : 0 < r) (hu : r ≤ 1) (hb : 0 < b)
    (n₀ N : ℕ) {state : ℕ → Ω → ℕ} {G : ℕ → Ω → ℝ}
    (hi : ∀ n, Integrable (G n) μ)
    (he : ∀ n, (∫ u, price r (state n u) ∂μ) = price r n₀ + ∫ u, G n u ∂μ)
    (hg : ∀ n, ∀ᵐ u ∂μ, ∃ d : ℝ → ℝ,
      IntervalIntegrable d volume 0 (stop τ n u).toReal ∧
      (∫ s in (0:ℝ)..(stop τ n u).toReal, d s) = G n u ∧
      ∀ s ∈ Ioo (0:ℝ) (stop τ n u).toReal,
        ∃ (i : ℕ) (Y : I → ℝ) (post : I → ℕ), i ≤ N ∧ (∑ l, Y l ≤ b) ∧
        (∀ l, 0 ≤ Y l) ∧ (∃ l, post l < i ∧ 2*b*r ≤ Y l) ∧
        d s = ∑ l, Y l * (price r (post l) - price r i)) :
    (∫⁻ u, τ u ∂μ) ≤ ENNReal.ofReal (price r n₀ / (b*r^N)) ∧ ∀ᵐ u ∂μ, τ u ≠ ⊤ := by
  have hu' (n : ℕ) : 0 ≤ᵐ[μ] (fun u => price r (state n u)) :=
    Eventually.of_forall fun _ => sub_nonneg.mpr (pow_le_one₀ hr.le hu)
  have hc := mul_pos hb (pow_pos hr N)
  have hd (n : ℕ) : ∀ᵐ u ∂μ, G n u ≤ -(b*r^N)*(stop τ n u).toReal := by
    filter_upwards [hg n] with u hu''
    obtain ⟨d,hint,heq,he'⟩ := hu''
    have hp : (∫ s in (0:ℝ)..(stop τ n u).toReal, d s) ≤
        ∫ _ in (0:ℝ)..(stop τ n u).toReal, -(b*r^N) := by
      apply intervalIntegral.integral_mono_on_of_le_Ioo ENNReal.toReal_nonneg hint intervalIntegrable_const
      intro s hs
      obtain ⟨i,Y,post,hj,hz,hy,hl,hx⟩ := he' s hs
      rw [hx]
      exact driftBound hr hu hj hb hz hy hl
    rwa [intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_comm _ (-(b*r^N)),heq] at hp
  have ht := stopped hm hc hi hu' he hd
  exact ⟨ht,ae_lt_top hm (ht.trans_lt ENNReal.ofReal_lt_top).ne |>.mono (fun _ h => h.ne)⟩

end RenewableSelfRevision.TrialAudit

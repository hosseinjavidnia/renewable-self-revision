import RenewableSelfRevision.Ensemble.Crack
import RenewableSelfRevision.Ensemble.Coincident
import RenewableSelfRevision.Hardware.Threshold

open Set Real Filter Topology MeasureTheory RenewableSelfRevision.Formation
noncomputable section
namespace RenewableSelfRevision.Ensemble.Pilot

/- Charging the event of m or more shunt-free pilots on the damaged
potential path. Only the first missing receipt is needed for veto. -/
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ]

def intact (E : Set Ω) (T : ℕ → Set Ω) : ℕ → Set Ω
  | 0 => E
  | n+1 => intact E T n ∩ T n

theorem detect (E : Set Ω) (T : ℕ → Set Ω) (m : ℕ) {ζ : ℝ} (hz : ζ ≤ 1)
    (h : ∀ i < m, μ.real (intact E T (i+1)) ≤ (1-ζ)*μ.real (intact E T i)) :
    μ.real (intact E T m) ≤ (1-ζ)^m*μ.real E ∧
    (1-(1-ζ)^m)*μ.real E ≤ μ.real (E \ intact E T m) := by
  have he : μ.real (intact E T m) ≤ (1-ζ)^m * μ.real E := by
    induction m with
    | zero => simp [intact]
    | succ m ih =>
      rw [pow_succ',mul_assoc]
      exact (h m (by omega)).trans (mul_le_mul_of_nonneg_left
        (ih fun i hi => h i (by omega)) (sub_nonneg.mpr hz))
  have hh : E ⊆ E \ intact E T m ∪ intact E T m :=
    fun ω hω => (em (ω ∈ intact E T m)).elim Or.inr fun hx => Or.inl ⟨hω,hx⟩
  exact ⟨he,by linarith [(measureReal_mono (μ:=μ) hh).trans (measureReal_union_le _ _)]⟩

theorem finite_batch {ζ θ e : ℝ} (hz : ζ ∈ Ioc (0:ℝ) 1) (he : 0 < e) :
    ∀ᶠ n : ℕ in atTop, θ*(1-ζ)^n < e := by
  have hh : Tendsto (fun n : ℕ => θ*(1-ζ)^n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hz.2)
      (sub_lt_self _ hz.1)).const_mul θ
  exact hh.eventually (gt_mem_nhds he)

theorem sample {m j : ℕ} (hm : 7000 ≤ m) (hj : j ≤ 30) :
    (1-(0.001:ℝ))^m < 0.001 ∧ 1-(1-(0.001:ℝ))^j ≤ 0.03 := by
  constructor
  · have he := (RenewableSelfRevision.Hardware.Scale.elementary
      (show (0.001:ℝ) ∈ Icc 0 1 by norm_num) m).1
    have hh := pow_lt_pow_left₀ exp_one_gt_d9 (by norm_num) (by decide : (7:ℕ) ≠ 0)
    rw [←exp_nat_mul] at hh
    norm_num at hh
    have hp : exp (-7) < 0.001 := by
      rw [exp_neg,inv_lt_iff_one_lt_mul₀ (exp_pos _)]
      linarith
    have hq : exp (-((m:ℝ)*0.001)) ≤ exp (-7) :=
      exp_le_exp.mpr (by linarith [show (7000:ℝ) ≤ m by exact_mod_cast hm])
    linarith
  exact (RenewableSelfRevision.Hardware.Scale.elementary
    (show (0.001:ℝ) ∈ Icc 0 1 by norm_num) j).2.trans
      (by linarith [show (j:ℝ) ≤ 30 by exact_mod_cast hj])

def lower (p γ u q l θ d b : ℝ) :=
  p*γ*u^2*q*l/2*((2-θ)*l+θ*d*b)

/-- First-turn and first-stay potential masses are measured after the
actual entry losses. On detection use passive service on the next demand.
A failed unperturbed admission need never count in the lower event. -/
theorem conditional {p γ u q l θ d b S L M c a r : ℝ}
    (hu : 0 ≤ u) (hq : 0 ≤ q) (hl : 0 ≤ l)
    (hθ : θ ∈ Icc (0:ℝ) 1) (hd : 0 ≤ d) (hb : 0 ≤ b)
    (hL : p*γ*u*l/2 ≤ L) (hM : p*γ*u*l/2 ≤ M)
    (hc : L*q*u*l ≤ c) (ha : M*(1-θ)*q*u*l ≤ a)
    (hr : M*θ*d*q*u*b ≤ r) (hf : c+a+r ≤ S) :
    lower p γ u q l θ d b ≤ S := by
  have he := sub_nonneg.mpr hθ.2
  have h₀ := hθ.1
  unfold lower
  linarith only [hf,hc,ha,hr,mul_le_mul_of_nonneg_right hL (show 0 ≤ q*u*l by positivity),
    mul_le_mul_of_nonneg_right hM (show 0 ≤ (1-θ)*q*u*l by positivity),
    mul_le_mul_of_nonneg_right hM (show 0 ≤ θ*d*q*u*b by positivity)]

theorem verified {p γ u q d : ℝ} (hp : 0.995 ≤ p) (hγ : 0.999 ≤ γ)
    (hu : 0.999 ≤ u) (hq : 0.999 ≤ q) (hd : 0.999 ≤ d) :
    0.5627 < lower p γ u q Plant.catalyst.strong 0.4 d 0.40 ∧
    0.7728 < lower p γ u q Plant.exchange.strong 0.4 d 0.49 := by
  have he {l b : ℝ} (hl : 0 < l) (hb : 0 < b) :
      lower 0.995 0.999 0.999 0.999 l 0.4 0.999 b ≤ lower p γ u q l 0.4 d b := by
    unfold lower
    gcongr
  exact ⟨lt_of_lt_of_le (by norm_num [lower,Plant.strong])
      (he (l:=Plant.catalyst.strong) (b:=0.40) (by norm_num [Plant.strong]) (by norm_num)),
    lt_of_lt_of_le (by norm_num [lower,Plant.strong])
      (he (l:=Plant.exchange.strong) (b:=0.49) (by norm_num [Plant.strong]) (by norm_num))⟩

end RenewableSelfRevision.Ensemble.Pilot



namespace RenewableSelfRevision.Ensemble.Pilot
open RenewableSelfRevision.Ensemble.Information

/-- All post-impact channels enter this hypothesis. The final function
may be randomized, and represents actual powered opening. -/
theorem limited {H O : Type*} [Fintype O]
    {P Q : ℕ → H → O → ℝ} (next : H → O → H)
    {f : H → ℝ} (hf : ∀ h, f h ∈ Icc (0:ℝ) 1)
    (hp : ∀ i, law (P i)) (hq : ∀ i, law (Q i)) (h : H) (j : ℕ)
    (hj : j ≤ 30) (hd : ∀ i < j, ∀ h, osc (P i h) (Q i h) ≤ 0.001) :
    answer P next f j h - answer Q next f j h ≤ 0.03 := by
  let δ := List.replicate j (0.001:ℝ)
  have he : ∀ i, ∀ hi : i < δ.length,
      δ[i] ≤ 1 ∧ ∀ h, osc (P i h) (Q i h) ≤ δ[i] := by
    intro i hi
    rw [List.getElem_replicate]
    exact ⟨by norm_num,hd i (by simpa [δ] using hi)⟩
  have hh := adaptive next hp hq h δ he hf
  simp only [δ,List.length_replicate,List.map_replicate,List.prod_replicate] at hh
  exact hh.trans (sample (m:=7000) le_rfl hj).2

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem admission {θ ζ : ℝ} {M F : Set Ω} {n : ℕ} (T : ℕ → Set Ω)
    (hz : ζ ≤ 1) (hm : μ.real M ≤ θ)
    (h : ∀ i < n, μ.real (intact M T (i+1)) ≤ (1-ζ)*μ.real (intact M T i))
    (hf : F ⊆ intact M T n) : μ.real F ≤ θ*(1-ζ)^n :=
  (measureReal_mono hf).trans ((detect M T n hz h).1.trans
    ((mul_le_mul_of_nonneg_left hm (pow_nonneg (sub_nonneg.mpr hz) _)).trans_eq (mul_comm ..)))

end RenewableSelfRevision.Ensemble.Pilot

import RenewableSelfRevision.HistoricalFieldClosure.CycleSector

/-! Any target phase is reached by prescribing at most five holds. Keep each
waiting time at most one sixth, and use the exact remaining survival factor. -/
noncomputable section
namespace RenewableSelfRevision.HistoricalFieldClosure
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped ENNReal
open HistoricalFieldAudit
open scoped NNReal
namespace Cycle
variable {ι : Type*} [Fintype ι]
variable (m : ι → Mode) (c : Fin 6 → ι → ℝ)
    (G : Gate (Unit × (ι → ℝ))) {r : ℝ} (hr : 0 < r)

def q (r η s u : ℝ) := ENNReal.ofReal (exp (-(r*(u-s)))*(r*η))
def coeff (r η s : ℝ) (n : ℕ) :=
  ENNReal.ofReal (exp (-(r*(1-s)))) * (ENNReal.ofReal (r*η)*ENNReal.ofReal (1/6))^n

theorem coeff_succ (r η s : ℝ) (n : ℕ) (D : ℝ≥0∞) :
    coeff r η s (n+1)*D =
      ∫⁻ u in Ioc s (s+1/6), q r η s u * (coeff r η u n * D) := by
  have he (u : ℝ) : q r η s u * (coeff r η u n * D) =
      ENNReal.ofReal (r*η) * (coeff r η s n * D) := by
    unfold q coeff
    rw [ENNReal.ofReal_mul (exp_pos _).le]
    have hh : ENNReal.ofReal (exp (-(r*(u-s)))) * ENNReal.ofReal (exp (-(r*(1-u)))) =
        ENNReal.ofReal (exp (-(r*(1-s)))) := by
      rw [← ENNReal.ofReal_mul (exp_pos _).le,← exp_add]
      congr 2;ring
    rw [← hh]
    ac_rfl
  simp_rw [he]
  rw [setLIntegral_const,Real.volume_Ioc,add_sub_cancel_left,coeff,coeff,pow_succ]
  ac_rfl

def rotate (i : Fin 6) (n : ℕ) := (fun x : Fin 6 => x+1)^[n] i

def embed (j : Fin 6) (y : ι → ℝ) : E ι := (j,(),y)
omit [Fintype ι] in
theorem embed_meas (j : Fin 6) : Measurable (embed (ι:=ι) j) :=
  measurable_const.prodMk (measurable_const.prodMk measurable_id)

variable {A : Set (E ι)} (hA : MeasurableSet A) {B : ι → ℝ}
    (hb : ∀ i j, |c i j / (m j).a| ≤ B j)
    (hG : ∀ z, G.read z ≤ 1) (hg : ∀ z, 0 < G.read z)

include hA hb hG

theorem base [Nonempty ι] (i : Fin 6) {y : ι → ℝ} (hy : ∀ j, |y j| ≤ B j)
    {s : ℝ} (hs : s ≤ 1) (η : ℝ) :
    coeff r η s 0 * (Noise.lower m B * volume (embed i ⁻¹' A ∩ cube ι)) ≤
      ∫⁻ w in Noise.good m B, term m c G hr A 0 i y s w ∂Noise.law ι := by
  rw [coeff,pow_zero,mul_one]
  refine le_trans (mul_le_mul' le_rfl (Noise.endpoint_lower m B
    (shift_bound m c hb i hy hs) (embed_meas i hA))) ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun w => ?_
  rw [exact_zero _ _ _ _ hA]
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal (survive_lower m c G hr hG i y hs w)) le_rfl

include hg

theorem count [Nonempty ι] {η : ℝ} (he : 0 < η)
    (hη : ∀ (w : ι → Path), w ∈ Noise.good m B → ∀ u ∈ Icc (0:ℝ) 1,
      ∀ y : ι → ℝ, (∀ j, |y j| ≤ B j) → η ≤ G.read ((),y + Noise.z m w u))
    (n : ℕ) (i : Fin 6) {y : ι → ℝ} (hy : ∀ j, |y j| ≤ B j)
    {s : ℝ} (hs : 0 ≤ s) (ht : s+n/6 ≤ 1) :
    coeff r η s n * (Noise.lower m B * volume (embed (rotate i n) ⁻¹' A ∩ cube ι)) ≤
      ∫⁻ w in Noise.good m B, term m c G hr A n i y s w ∂Noise.law ι := by
  induction n generalizing i y s with
  | zero =>
    exact base m c G hr hA hb hG i hy (by simpa using ht) η
  | succ n ih =>
    rw [show rotate i (n+1) = rotate (i+1) n from rfl,coeff_succ]
    rw [Nat.cast_succ] at ht
    have hu : s+1/6 ≤ 1 := by linarith [Nat.cast_nonneg (α:=ℝ) n]
    have hq : Measurable (q r η s) := by unfold q; fun_prop
    refine le_trans ?_ ((swap m c G hr hA n i y s B hq).symm.le.trans ?_)
    · refine setLIntegral_mono' measurableSet_Ioc fun u hu' => ?_
      exact mul_le_mul' le_rfl (ih _ (shift_bound m c hb i hy hu'.1.le) (hs.trans hu'.1.le)
        (by linarith [hu'.2]))
    refine setLIntegral_mono' (Noise.good_meas m B) fun w hw => ?_
    rw [exact_succ _ _ _ _ hA hg]
    refine le_trans ?_ (lintegral_mono_set (Ioc_subset_Ioc_right hu))
    refine setLIntegral_mono' measurableSet_Ioc fun u hu' => mul_le_mul' ?_ le_rfl
    exact jump_lower m c G hr hb hG i hy he hu'.1.le w
      (hη w hw u ⟨hs.trans hu'.1.le,hu'.2.trans hu⟩)

end Cycle
end RenewableSelfRevision.HistoricalFieldClosure

import RenewableSelfRevision.HistoricalInformation.Testing

noncomputable section
namespace RenewableSelfRevision.HistoricalInformation
open Real MeasureTheory InformationTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal Classical ProbabilityTheory

variable {X : Type*} [MeasurableSpace X] {μ ν : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {d c B : ℝ} {S : Set X}

def tv (μ ν : Measure X) := sSup ((fun s => μ.real s - ν.real s) '' {s | MeasurableSet s})

theorem bounds (hk : klDiv μ ν ≤ ENNReal.ofReal d) (hd : 0 ≤ d)
    (hs : MeasurableSet S) :
    exp (-d)/2 ≤ 1 - tv μ ν ∧ 1 - tv μ ν ≤ μ.real Sᶜ + ν.real S := by
  let A := (fun s => μ.real s - ν.real s) '' {s | MeasurableSet s}
  have hw : μ.real S - ν.real S ∈ A := ⟨S,hs,rfl⟩
  have hu : ∀ a ∈ A, a ≤ 1 - exp (-d)/2 := by
    rintro a ⟨s,h,rfl⟩
    have hh := test hk hd (show MeasurableSet s from h)
    rw [measureReal_compl h,measureReal_univ_eq_one] at hh
    linarith
  have hh : tv μ ν ≤ 1 - exp (-d)/2 := csSup_le ⟨_,hw⟩ hu
  have hl : μ.real S - ν.real S ≤ tv μ ν := le_csSup ⟨_,hu⟩ hw
  rw [measureReal_compl hs,measureReal_univ_eq_one]
  constructor <;>linarith

theorem identical (hk : klDiv μ ν ≤ ENNReal.ofReal 0)
    (hs : MeasurableSet S) : μ.real Sᶜ + ν.real S = 1 := by
  have he : μ = ν := klDiv_eq_zero_iff.mp (nonpos_iff_eq_zero.mp (by simpa using hk))
  rw [he,measureReal_compl hs,measureReal_univ_eq_one]
  ring

theorem charge {n : ℕ} (hc : 0 < c) (hb : n*c ≤ B) :
    n ≤ ⌊B/c⌋₊ := Nat.le_floor ((le_div_iff₀ hc).mpr hb)

variable (P Q : ℕ → Measure X) [∀ j, IsProbabilityMeasure (P j)]
    [∀ j, IsProbabilityMeasure (Q j)] (K L : ℕ → Kernel X X)
    [∀ j, IsMarkovKernel (K j)] [∀ j, IsMarkovKernel (L j)] (A : ℕ → Set X)

theorem padded (n : ℕ) (hd : 0 ≤ d) (h₀ : P 0 = Q 0)
    (hp : ∀ j < n, P (j+1) = K j ∘ₘ P j) (hq : ∀ j < n, Q (j+1) = L j ∘ₘ Q j)
    (ha : ∀ j < n, MeasurableSet (A j))
    (hk : ∀ j < n, ∀ᵐ x ∂P j, klDiv (K j x) (L j x) ≤ ENNReal.ofReal
      ((A j).indicator (fun _ => d) x)) :
    klDiv (P n) (Q n) ≤ ENNReal.ofReal ((∑ j ∈ Finset.range n,(P j).real (A j))*d) ∧
    (∑ j ∈ Finset.range n,(P j).real (A j))*d ≤ n*d := by
  refine ⟨?_,mul_le_mul_of_nonneg_right ?_ hd⟩
  · induction n with
    | zero => simp [h₀]
    | succ n ih =>
      have hi := ih (fun j hj => hp j (by omega)) (fun j hj => hq j (by omega))
        (fun j hj => ha j (by omega)) (fun j hj => hk j (by omega))
      have ht := ha n (by omega)
      have hc := chain (K n) (L n) hi (mul_nonneg (Finset.sum_nonneg
        fun j _ => measureReal_nonneg) hd)
        ((integrable_const d).indicator ht)
        (ae_of_all _ fun x => Set.indicator_nonneg (fun _ _ => hd) _) (hk n (by omega))
      rw [hp n (by omega),hq n (by omega),Finset.sum_range_succ,add_mul]
      rw [integral_indicator ht,setIntegral_const,smul_eq_mul] at hc
      exact hc
  · simpa only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one] using
      Finset.sum_le_sum (s:=Finset.range n) (fun j _ =>
        show (P j).real (A j) ≤ 1 from measureReal_le_one)

theorem binary {δ : ℝ} (hd : 0 < δ) (hu : δ < 1/2) :
    (1/2+δ)*log ((1/2+δ)/(1/2-δ))+(1/2-δ)*log ((1/2-δ)/(1/2+δ)) =
      2*δ*log ((1+2*δ)/(1-2*δ)) := by
  rw [show (1+2*δ)/(1-2*δ) = (1/2+δ)/(1/2-δ) by
        apply (div_eq_div_iff (by linarith) (by linarith)).mpr;ring,
    log_div (by linarith) (by linarith),log_div (by linarith) (by linarith)]
  ring

theorem twenty : 19 < 5*log 5 / log (3/2) ∧ 5*log 5 / log (3/2) < 20 := by
  have hh : 0 < log (3/2) := log_pos (by norm_num)
  rw [lt_div_iff₀ hh,div_lt_iff₀ hh]
  constructor
  · simpa only [log_pow,Nat.cast_ofNat] using log_lt_log
      (show (0:ℝ) < (3/2)^19 by positivity) (show (3/2:ℝ)^19 < 5^5 by norm_num)
  · simpa only [log_pow,Nat.cast_ofNat] using log_lt_log
      (show (0:ℝ) < 5^5 by positivity) (show (5:ℝ)^5 < (3/2)^20 by norm_num)

end RenewableSelfRevision.HistoricalInformation

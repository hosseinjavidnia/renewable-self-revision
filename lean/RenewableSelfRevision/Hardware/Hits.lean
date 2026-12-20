import RenewableSelfRevision.Hardware.Eight

open Set Real MeasureTheory Finset
open scoped Classical
noncomputable section
namespace RenewableSelfRevision.Hardware

variable {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] (μ : Measure Ω) (A : I → Set Ω)

def mean := ∑ i, μ.real (A i)
def second := ∑ i, ∑ j, μ.real (A i ∩ A j)

variable [IsProbabilityMeasure μ]

theorem square_hits (h : ∀ i, MeasurableSet (A i)) :
    (mean μ A)^2 ≤ μ.real (⋃ i, A i) * second μ A := by
  let Z (x : Ω) : ℝ := ∑ i, (A i).indicator (1 : Ω → ℝ) x
  let B := ⋃ i, A i
  have hb : MeasurableSet B := MeasurableSet.iUnion h
  have hh (i : I) : Integrable ((A i).indicator (1 : Ω → ℝ)) μ :=
    (integrable_const _).indicator (h i)
  have hk (i j : I) : Integrable ((A i ∩ A j).indicator (1 : Ω → ℝ)) μ :=
    (integrable_const _).indicator ((h i).inter (h j))
  have hi : Integrable Z μ := integrable_finset_sum _ (fun i _ => hh i)
  have hz : ∫ x, Z x ∂μ = mean μ A := by
    rw [mean,show Z = _ from rfl,integral_finset_sum _ (fun i _ => hh i)]
    exact sum_congr rfl fun i _ => integral_indicator_one (h i)
  have hs : (fun x => Z x ^ 2) =
      fun x => ∑ i, ∑ j, (A i ∩ A j).indicator (1 : Ω → ℝ) x := by
    ext x
    simp only [Z,sq,sum_mul,mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
      by_cases hx : x ∈ A i <;> by_cases hy : x ∈ A j <;> simp [hx,hy]
  have hs' (i : I) : Integrable (fun x => ∑ j, (A i ∩ A j).indicator (1 : Ω → ℝ) x) μ :=
    integrable_finset_sum _ fun j _ => hk i j
  have h2 : Integrable (fun x => Z x ^2) μ := by
    rw [hs]; exact integrable_finset_sum _ fun i _ => hs' i
  have ht : ∫ x, Z x ^ 2 ∂μ = second μ A := by
    rw [hs,second,integral_finset_sum _ (fun i _ => hs' i)]
    refine sum_congr rfl fun i _ => ?_
    rw [integral_finset_sum _ (fun j _ => hk i j)]
    exact sum_congr rfl fun j _ => integral_indicator_one ((h i).inter (h j))
  have hs0 : 0 ≤ mean μ A := sum_nonneg fun i _ => measureReal_nonneg
  have hm : mean μ A ≤ μ.real B * (Fintype.card I:ℝ) := by
    rw [mul_comm,← nsmul_eq_mul,← Finset.card_univ,← Finset.sum_const]
    exact sum_le_sum fun i _ => measureReal_mono (subset_iUnion A i)
  by_cases hp : μ.real B = 0
  · rw [hp,zero_mul] at hm
    have hh' : mean μ A = 0 := le_antisymm hm hs0
    change _ ≤ μ.real B * _
    rw [hp,hh'];simp
  have hp0 := lt_of_le_of_ne measureReal_nonneg (Ne.symm hp)
  let c := mean μ A / μ.real B
  have hb' : Integrable (B.indicator (1 : Ω → ℝ)) μ := (integrable_const _).indicator hb
  have he : ∫ x, 2*c*Z x ∂μ ≤ ∫ x, Z x ^ 2 + c^2*B.indicator (1 : Ω → ℝ) x ∂μ := by
    apply integral_mono (hi.const_mul _) (h2.add (hb'.const_mul (c^2)))
    intro x
    by_cases hx : x ∈ B
    · simp only [Pi.add_apply,Set.indicator_of_mem hx,Pi.one_apply,mul_one]
      nlinarith [sq_nonneg (Z x - c)]
    have he : Z x = 0 := by
      unfold Z
      exact sum_eq_zero fun i _ => indicator_of_notMem
        (show x ∉ A i from fun h' => hx (mem_iUnion.mpr ⟨i,h'⟩)) _
    simp [he,hx]
  rw [integral_const_mul,integral_add h2 (hb'.const_mul (c^2)),
    integral_const_mul, integral_indicator_one hb,hz,ht] at he
  unfold c at he
  field_simp at he
  change _ ≤ μ.real B * _
  linarith

omit [IsProbabilityMeasure μ] in
theorem off_diagonal {p : ℝ} (h : ∀ i j, i ≠ j → μ.real (A i ∩ A j) ≤ p) :
    second μ A ≤ mean μ A + Fintype.card I * ((Fintype.card I:ℝ)-1) * p := by
  let n : ℝ := Fintype.card I
  have hh (i : I) : (∑ j, μ.real (A i ∩ A j)) ≤ μ.real (A i) + (n-1)*p := by
    calc
      _ ≤ ∑ j : I, (p + if i = j then μ.real (A i) - p else 0) := by
        apply sum_le_sum
        intro j _
        by_cases he : i = j
        · subst j; simp
        simpa [he] using h i j he
      _ = _ := by
        rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,sum_ite_eq,if_pos (Finset.mem_univ i)]
        unfold n;ring
  refine (sum_le_sum (s := univ) (fun i _ => hh i)).trans_eq ?_
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,mean]
  unfold n;ring

theorem factorial {p : ℝ} (hp : 0 ≤ p) (h : ∀ i j, i ≠ j → μ.real (A i ∩ A j) ≤ p)
    (hm : ∀ i, MeasurableSet (A i)) :
    (mean μ A)^2 ≤ μ.real (⋃ i, A i) * (mean μ A + (Fintype.card I:ℝ)^2 * p) ∧
    μ.real (⋃ i, A i) ≤ min 1 (mean μ A) := by
  refine ⟨(square_hits μ A hm).trans (mul_le_mul_of_nonneg_left ?_ measureReal_nonneg),
    le_min measureReal_le_one (measureReal_iUnion_fintype_le A)⟩
  apply (off_diagonal μ A h).trans
  gcongr
  nlinarith [Nat.cast_nonneg (α:=ℝ) (Fintype.card I)]

theorem pairwise_seed {q : ℝ} (hn : 0 < Fintype.card I)
    (h : ∀ i, μ.real (A i) = q/Fintype.card I)
    (hi : ∀ i j, i ≠ j → μ.real (A i ∩ A j) = μ.real (A i)*μ.real (A j))
    (hm : ∀ i, MeasurableSet (A i)) :
    mean μ A = q ∧ second μ A = q + (1-1/Fintype.card I)*q^2 ∧
      q^2 ≤ μ.real (⋃ i, A i) * (q + (1-1/Fintype.card I)*q^2) := by
  have hp : (0:ℝ) < Fintype.card I := by exact_mod_cast hn
  have he : mean μ A = q := by
    simp [mean,h,mul_div_cancel₀ _ hp.ne']
  let r := q/Fintype.card I
  have hf (i j : I) : μ.real (A i ∩ A j) = r^2 + if i = j then r-r^2 else 0 := by
    by_cases h' : i = j
    · subst j; simp [h,r]
    simp [hi i j h',h,h',r,sq]
  have hs : second μ A = q + (1-1/Fintype.card I)*q^2 := by
    unfold second
    simp [hf,sum_add_distrib,r]
    field_simp
    ring
  exact ⟨he,hs, by simpa only [he,hs] using square_hits μ A hm⟩

end RenewableSelfRevision.Hardware

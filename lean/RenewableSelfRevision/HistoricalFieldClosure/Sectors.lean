import RenewableSelfRevision.HistoricalFieldClosure.InterlaceMass

/-! Exact jump count sectors and a geometric nonexplosion estimate. -/
noncomputable section
namespace RenewableSelfRevision.HistoricalFieldClosure.Interlace
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped ENNReal
variable {H : Type*} [MeasurableSpace H] (L : Interlace H)

def iter (T : ℝ) : ℕ → Kernel H H
  | 0 => Kernel.id
  | n+1 => iter T n ∘ₖ L.first T

def sector (T : ℝ) (n : ℕ) := L.silent T ∘ₖ L.iter T n
def total (T : ℝ) := Kernel.sum (L.sector T)

theorem iter_succ (T : ℝ) (n : ℕ) :
    L.iter T (n+1) = L.first T ∘ₖ L.iter T n := by
  induction n with
  | zero => simp [iter]
  | succ n ih =>
    rw [iter]
    conv_lhs => rw [ih,Kernel.comp_assoc]
    rfl

theorem sector_succ (T : ℝ) (n : ℕ) :
    L.sector T (n+1) = L.sector T n ∘ₖ L.first T := by
  rw [sector,iter,← Kernel.comp_assoc,sector]

theorem truncate (T : ℝ) (x : H) (n : ℕ) :
    (∑ i ∈ Finset.range n, L.sector T i x univ) + L.iter T n x univ = 1 := by
  induction n with
  | zero => simp [iter]
  | succ n ih =>
    rw [Finset.sum_range_succ,add_assoc,L.iter_succ,sector,
      Kernel.comp_apply' _ _ _ MeasurableSet.univ,Kernel.comp_apply' _ _ _ MeasurableSet.univ,
      ← lintegral_add_left ((L.silent T).measurable_coe MeasurableSet.univ)]
    simp_rw [L.normalized]
    simpa only [lintegral_const,one_mul] using ih

theorem iter_bound (T a : ℝ) (n : ℕ) (x : H) (ha : a ≤ L.now x) :
    L.iter T n x univ ≤ ENNReal.ofReal (1-exp (-(L.B*(T-a)))) ^ n := by
  induction n generalizing x with
  | zero => simp [iter]
  | succ n ih =>
    let q := ENNReal.ofReal (1-exp (-(L.B*(T-a))))
    rw [iter,Kernel.comp_apply' _ _ _ MeasurableSet.univ]
    refine le_trans (L.first_dominated T x ((L.iter T n).measurable_coe MeasurableSet.univ)
      (measurable_const (a:=q^n)) fun y hy => ih y (ha.trans hy.1.le)) ?_
    rw [lintegral_const,pow_succ]
    refine mul_le_mul' le_rfl ?_
    by_cases ht : L.now x ≤ T
    · exact L.first_bound ha ht
    · simp [L.first_mass,Ioc_eq_empty (not_lt.mpr (le_of_not_ge ht))]

theorem no_explosion (T : ℝ) (x : H) :
    Tendsto (fun n => L.iter T n x univ) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one ?_) (fun _ => zero_le _)
    (fun n => L.iter_bound T (L.now x) n x le_rfl)
  exact ENNReal.ofReal_lt_one.mpr (sub_lt_self _ (exp_pos _))

theorem total_mass (T : ℝ) (x : H) : L.total T x univ = 1 := by
  rw [total,Kernel.sum_apply' _ _ MeasurableSet.univ]
  have h := (ENNReal.tendsto_nat_tsum (fun n => L.sector T n x univ)).add
    (L.no_explosion T x)
  rw [add_zero] at h
  simp_rw [L.truncate] at h
  exact tendsto_nhds_unique h tendsto_const_nhds

instance prob_total (T : ℝ) : IsMarkovKernel (L.total T) :=
  ⟨fun x => ⟨L.total_mass T x⟩⟩

theorem shifted_sum (f : ℕ → H → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) (x : H) (μ : Measure H)
    (h : ∀ i, f (i+1) x = ∫⁻ y, f i y ∂μ) :
    (∑' i, f i x) = f 0 x + ∫⁻ y, ∑' i, f i y ∂μ := by
  have hh : Summable (fun i => f (i+1) x) := ENNReal.summable
  refine (tsum_eq_zero_add' hh).trans (congrArg (fun z => f 0 x + z) ?_)
  refine Eq.trans (tsum_congr h) ?_
  exact (lintegral_tsum (μ:=μ) (f:=f) (fun i => (hf i).aemeasurable)).symm

theorem renew (T : ℝ) (x : H) {A : Set H} (hA : MeasurableSet A) :
    L.total T x A = L.silent T x A + ∫⁻ y, L.total T y A ∂L.first T x := by
  simp_rw [total,Kernel.sum_apply' _ _ hA]
  have he : L.silent T = L.sector T 0 := by simp [sector,iter]
  rw [he]
  refine shifted_sum (fun i y => L.sector T i y A)
    (fun i => (L.sector T i).measurable_coe hA) x (L.first T x) ?_
  intro i
  dsimp only
  rw [L.sector_succ,Kernel.comp_apply' _ _ _ hA]

end RenewableSelfRevision.HistoricalFieldClosure.Interlace

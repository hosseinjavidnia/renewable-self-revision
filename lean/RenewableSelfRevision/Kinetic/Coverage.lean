import RenewableSelfRevision.Kinetic.Observation

/-! Simultaneous unconditional price of all errors on acquired prefixes,
including adaptively selected counts and candidates. -/
noncomputable section
namespace RenewableSelfRevision.Kinetic
open Learning Predictor First Set Real Filter Topology MeasureTheory
open scoped Classical

variable {Ω : Type*} {m : MeasurableSpace Ω}
    {μ : Measure Ω} {F : Filtration ℕ m} {η J n k b h t : ℝ}

def rad (η J n : ℝ) := sqrt (log (2*J*n*(n+1)/η)/(2*n))
def lo (p r : ℝ) := max 0 (p-r)
def hi (p r : ℝ) := min 1 (p+r)

theorem twice (η J n : ℝ) : radius (η/J) n = 2*rad η J n := by
  have he : 2*n*(n+1)/(η/J) = 2*J*n*(n+1)/η := by
    simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
    ring
  rw [radius,rad,he]
  rw [show 2*log (2*J*n*(n+1)/η)/n = 4*(log (2*J*n*(n+1)/η)/(2*n)) by ring,
    sqrt_mul (by norm_num),show sqrt 4 = 2 by rw [show (4:ℝ) = 2^2 by norm_num,sqrt_sq (by norm_num)]]

theorem vanishes (hη : 0 < η) (hJ : η ≤ J) :
    Tendsto (fun n : ℕ => rad η J n) atTop (𝓝 0) := by
  have h := hη.trans_le hJ
  have ht := (radius_tends (div_pos hη h) ((div_le_one h).mpr hJ)).div_const 2
  simp only [twice,zero_div,mul_div_cancel_left₀ _ (show (2:ℝ) ≠ 0 by norm_num)] at ht
  exact ht

theorem clip {p y r : ℝ} (hp : p ∈ Icc (0:ℝ) 1) (he : |y-p| ≤ r) :
    p ∈ Icc (lo y r) (hi y r) := by
  obtain ⟨hl,hu⟩ := abs_le.mp he
  exact ⟨max_le hp.1 (by linarith),le_min hp.2 (by linarith)⟩

theorem retained_radius (T : Assay μ F) {ω : Ω}
    (hu : ω ∉ ⋃ i, missed T.lift (η/J) i)
    {r : ℕ} (hn : 0 < count T r ω) :
    |empirical T r ω - average T r ω| ≤ rad η J (count T r ω) := by
  obtain ⟨i,hi⟩ := natural_count T.lift r ω
  change count T r ω = i at hi
  cases i with
  | zero => simp [hi] at hn
  | succ i =>
    push_cast at hi
    by_contra! h
    have hh := miss_subset T hn _ (show ω ∈ miss T (count T r ω) _ from ⟨r,rfl,h.le⟩)
    simp only [hi,←twice] at hh
    exact hu (mem_iUnion.mpr ⟨i,hh⟩)

variable [IsProbabilityMeasure μ] {I : Type*} [Fintype I] [Nonempty I]
    {K B : I → ℝ} (T : ∀ i, Observation μ F (K i) (B i))

def failures (η : ℝ) := ⋃ i, ⋃ r, missed (T i).experiment.lift (η/Fintype.card I) r

theorem chance (hη : 0 < η) (hu : η ≤ 1) : μ.real (failures T η) ≤ η := by
  have hj : 0 < (Fintype.card I:ℝ) := by exact_mod_cast Fintype.card_pos
  have he : η ≤ (Fintype.card I:ℝ) := hu.trans (by exact_mod_cast Fintype.card_pos)
  refine (measureReal_iUnion_fintype_le _).trans ((Finset.sum_le_sum
    (fun i _ => coverage (T i).experiment.lift (div_pos hη hj) ((div_le_one hj).mpr he))).trans_eq ?_)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_div_cancel₀ _ hj.ne']

omit [Nonempty I] in
theorem anytime {ω : Ω} (hu : ω ∉ failures T η) (i : I) {r : ℕ}
    (hn : 0 < count (T i).experiment r ω) :
    |empirical (T i).experiment r ω - mark (K i) (B i)| ≤
      rad η (Fintype.card I) (count (T i).experiment r ω) := by
  rw [←(T i).mean hn]
  exact retained_radius _ (fun hx => hu (mem_iUnion.mpr ⟨i,hx⟩)) hn

omit [Nonempty I] in
theorem paid_interval {ω : Ω} (hu : ω ∉ failures T η) (i : I) {r : ℕ}
    (hn : 0 < count (T i).experiment r ω) (hh : 0 ≤ h) (ht : 0 < t) :
    let y := empirical (T i).experiment r ω
    let e := rad η (Fintype.card I) (count (T i).experiment r ω)
    repair (K i) h t ∈ Icc (transfer (B i) h t (lo y e)) (transfer (B i) h t (hi y e)) := by
  have hp := mark_range (T i).active (T i).waste
  exact interval (T i).active (T i).waste hh ht (le_max_left _ _) (min_le_left _ _)
    (clip ⟨hp.1,hp.2.le⟩ (anytime T hu i hn))

end RenewableSelfRevision.Kinetic

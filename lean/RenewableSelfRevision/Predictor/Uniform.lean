import RenewableSelfRevision.Predictor.Binary

noncomputable section
namespace RenewableSelfRevision.Predictor
open RenewableSelfRevision.Learning MeasureTheory ProbabilityTheory Set Real Topology Filter
open scoped ENNReal NNReal Classical

variable {Ω : Type*} {m : MeasurableSpace Ω}
    {μ : Measure Ω} {F : Filtration ℕ m}

variable [IsProbabilityMeasure μ] {J : Type*} [Fintype J] [Nonempty J]

def miss (T : Assay μ F) (n r : ℝ) :=
  {ω | ∃ k, count T k ω = n ∧ r ≤ |empirical T k ω - average T k ω|}

omit [IsProbabilityMeasure μ] in
theorem miss_subset (T : Assay μ F) {n : ℝ} (hn : 0 < n) (r : ℝ) :
    miss T n r ⊆ {ω | ∃ k, retained T.lift k ω = n ∧ n*(2*r) ≤ |centeredScore T.lift k ω|} := by
  rintro ω ⟨k,hk,h⟩
  refine ⟨k,hk,?_⟩
  rw [score_identity T k ω (by rwa [hk]),hk,abs_mul,abs_of_pos (by positivity : 0 < 2*n)]
  rw [←mul_assoc,mul_comm n 2]
  exact mul_le_mul_of_nonneg_left h (by positivity)

theorem miss_bound (T : Assay μ F) {n r : ℝ} (hn : 0 < n) (hr : 0 ≤ r) :
    μ.real (miss T n r) ≤ 2 / exp (2*n*r^2) := by
  refine (measureReal_mono (miss_subset T hn r)).trans
    ((attained_bound T.lift n (2*r) (by positivity)).trans_eq ?_)
  rw [show n*(2*r)^2/2=2*n*r^2 by ring]

def fixedRadius (η J n : ℝ) := sqrt (log (2*J/η)/(2*n))

theorem fixed_bound (T : Assay μ F) {η j n : ℝ} (hη : 0 < η) (he : η ≤ 1) (hj : 1 ≤ j)
    (hn : 0 < n) : μ.real (miss T n (fixedRadius η j n)) ≤ η/j := by
  have hh : 0 < j := by linarith
  have hl : 0 ≤ log (2*j/η) := log_nonneg ((le_div_iff₀ hη).mpr (by linarith))
  refine (miss_bound T hn (sqrt_nonneg _)).trans_eq ?_
  rw [sq_sqrt (by positivity),mul_div_cancel₀ _ (by positivity),exp_log (by positivity)]
  field_simp

def missFamily (T : J → Assay μ F) (η n : ℝ) :=
  ⋃ j, miss (T j) n (fixedRadius η (Fintype.card J) n)

theorem finite_checks (T : J → Assay μ F) {η n : ℝ}
    (hη : 0 < η) (he : η ≤ 1) (hn : 0 < n) : μ.real (missFamily T η n) ≤ η := by
  have hj : 0 < (Fintype.card J:ℝ) := by exact_mod_cast Fintype.card_pos
  have hh : 1 ≤ (Fintype.card J:ℝ) := by exact_mod_cast Fintype.card_pos
  refine (measureReal_iUnion_fintype_le _).trans ((Finset.sum_le_sum
    (fun j _ => fixed_bound (T j) hη he hh hn)).trans_eq ?_)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_div_cancel₀ _ hj.ne']

omit [IsProbabilityMeasure μ] [Nonempty J] in
theorem check_ok (T : J → Assay μ F) {η n : ℝ} {ω : Ω} (h : ω ∉ missFamily T η n)
    (j : J) {k : ℕ} (hk : count (T j) k ω = n) :
    |empirical (T j) k ω - average (T j) k ω| ≤ fixedRadius η (Fintype.card J) n :=
  le_of_not_gt fun he => h (mem_iUnion.mpr ⟨j,k,hk,he.le⟩)

def uniformRadius (η J a n : ℝ) := sqrt (log (2*J*a*(a+1)*n*(n+1)/η)/(2*n))

theorem radius_half (η J a n : ℝ) :
    radius (η/J/(a*(a+1))) n = 2*uniformRadius η J a n := by
  have he : 2*n*(n+1)/(η/J/(a*(a+1))) = 2*J*a*(a+1)*n*(n+1)/η := by
    simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
    ring
  rw [radius,uniformRadius,he]
  rw [show 2*log (2*J*a*(a+1)*n*(n+1)/η)/n =
    4*(log (2*J*a*(a+1)*n*(n+1)/η)/(2*n)) by ring,sqrt_mul (by norm_num),
    show sqrt 4 = 2 by rw [show (4:ℝ) = 2^2 by norm_num,sqrt_sq (by norm_num)]]


def startBad (T : ℕ → Assay μ F) (δ : ℝ) :=
  ⋃ a : ℕ, ⋃ i, missed (T (a+1)).lift (δ/(((a:ℝ)+1)*(a+1+1))) i

theorem starts (T : ℕ → Assay μ F) {δ : ℝ} (hd : 0 < δ) (he : δ ≤ 1) :
    μ.real (startBad T δ) ≤ δ := by
  let b := fun i : ℕ => δ/((i:ℝ)+1)
  refine spending _ (fun i => b i - b (i+1)) ?_ ?_
  · intro a
    have ha : (1:ℝ) ≤ ((a:ℝ)+1)*(a+1+1) := by
      nlinarith [(Nat.cast_nonneg (α:=ℝ) a)]
    have hh := he.trans ha
    refine (coverage (T (a+1)).lift (by positivity)
      ((div_le_one (by positivity)).mpr hh)).trans_eq ?_
    unfold b
    push_cast
    field_simp
    ring
  intro n
  rw [Finset.sum_range_sub']
  simp [b]
  positivity

def uniformBad (T : J → ℕ → Assay μ F) (η : ℝ) :=
  ⋃ j, startBad (T j) (η/Fintype.card J)

theorem uniform_bound (T : J → ℕ → Assay μ F) {η : ℝ}
    (hη : 0 < η) (he : η ≤ 1) : μ.real (uniformBad T η) ≤ η := by
  have hj : 0 < (Fintype.card J:ℝ) := by exact_mod_cast Fintype.card_pos
  have hh : 1 ≤ (Fintype.card J:ℝ) := by exact_mod_cast Fintype.card_pos
  have hp := (div_le_one hj).mpr (he.trans hh)
  refine (measureReal_iUnion_fintype_le _).trans ((Finset.sum_le_sum
    (fun j _ => starts (T j) (by positivity) hp)).trans_eq ?_)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_div_cancel₀ _ hj.ne']

omit [IsProbabilityMeasure μ] [Nonempty J] in
theorem uniform_ok (T : J → ℕ → Assay μ F) {η : ℝ} {ω : Ω}
    (h : ω ∉ uniformBad T η) (j : J) {a k : ℕ} (ha : 0 < a) (hk : 0 < count (T j a) k ω) :
    |empirical (T j a) k ω - average (T j a) k ω| ≤
      uniformRadius η (Fintype.card J) a (count (T j a) k ω) := by
  cases a with
  | zero => omega
  | succ a =>
    obtain ⟨i,hi⟩ := natural_count (T j (a+1)).lift k ω
    change count (T j (a+1)) k ω = i at hi
    cases i with
    | zero => simp [hi] at hk
    | succ i =>
      push_cast at hi
      by_contra! hf
      have hh := miss_subset (T j (a+1)) hk _ (show ω ∈ miss (T j (a+1)) _ _
        from ⟨k,rfl,hf.le⟩)
      simp only [hi,Nat.cast_succ,←radius_half] at hh
      exact h (mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨a,mem_iUnion.mpr ⟨i,hh⟩⟩⟩)

theorem physical_windows (T : J → Assay μ F) {η : ℝ} (hη : 0 < η) (he : η ≤ 1) :
    ∃ B : Set Ω, μ.real B ≤ η ∧ ∀ ω ∉ B, ∀ j a k, 0 < a →
      0 < count ((T j).start a) k ω →
      |empirical ((T j).start a) k ω - average ((T j).start a) k ω| ≤
      uniformRadius η (Fintype.card J) a (count ((T j).start a) k ω) :=
  ⟨_,uniform_bound (fun j => (T j).start) hη he,
    fun _ h j _ _ ha hk => uniform_ok _ h j ha hk⟩

end RenewableSelfRevision.Predictor


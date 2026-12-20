import RenewableSelfRevision.Response.Impact
import RenewableSelfRevision.Predictor.Arrival

noncomputable section
namespace RenewableSelfRevision.Response
open Filter Topology Set Real Finset
open scoped Classical
open RenewableSelfRevision.Predictor MeasureTheory
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {u a h t : ℝ}

structure Count (μ : Measure Ω) (u : ℝ) where
  n : Ω → ℕ
  measurable : Measurable n
  mass : ∀ i, μ.real {ω | n ω = i} = poisson u i

variable (X : Count μ u)

theorem Count.lower (m : ℕ) : μ.real {ω | X.n ω < m} = cdf m u := by
  have hh : {ω | X.n ω < m} = ⋃ i ∈ Finset.range m, {ω | X.n ω = i} := by
    ext ω
    simp
  rw [hh,measureReal_biUnion_finset]
  · exact sum_congr rfl fun i _ => X.mass i
  · intro i _ j _ hij
    exact disjoint_left.mpr fun _ hi hj => hij (Eq.trans (Eq.symm hi) hj)
  · intro i _
    exact X.measurable (measurableSet_singleton i)

theorem Count.upper (m : ℕ) : μ.real {ω | m ≤ X.n ω} = 1 - cdf m u := by
  rw [show {ω | m ≤ X.n ω} = {ω | X.n ω < m}ᶜ by ext; simp,measureReal_compl,
    X.lower,measureReal_univ_eq_one]
  exact X.measurable (Set.to_countable {n | n < m}).measurableSet

theorem Count.low_error (ha : 0 ≤ a) : μ.real {ω | cdf (X.n ω+1) u ≤ a} ≤ a := by
  let A := fun m => {ω | X.n ω < m ∧ cdf (X.n ω+1) u ≤ a}
  have hh (m : ℕ) : μ.real (A m) ≤ a := by
    induction m with
    | zero => simpa [A] using ha
    | succ m ih =>
      by_cases h : cdf (m+1) u ≤ a
      · exact (measureReal_mono (show A (m+1) ⊆ {ω | X.n ω < m+1} from fun _ h => h.1)).trans
          ((X.lower _).le.trans h)
      refine (measureReal_mono (show A (m+1) ⊆ A m from ?_)).trans ih
      intro ω hw
      rcases (Nat.le_of_lt_succ hw.1).eq_or_lt with he|hl
      · exact (h (he ▸ hw.2)).elim
      exact ⟨hl,hw.2⟩
  exact eventual_bound hh fun ω hω => (eventually_gt_atTop (X.n ω)).mono (fun _ hm => ⟨hm,hω⟩)

theorem Count.high_error (ha : 0 ≤ a) : μ.real {ω | 1-cdf (X.n ω) u ≤ a} ≤ a := by
  by_cases h : ∃ m, 1-cdf m u ≤ a
  · refine (measureReal_mono (show _ ⊆ {ω | Nat.find h ≤ X.n ω} from ?_)).trans
      ((X.upper _).le.trans (Nat.find_spec h))
    exact fun _ hh => Nat.find_min' h hh
  have hh : {ω | 1-cdf (X.n ω) u ≤ a} = ∅ :=
    eq_empty_of_forall_notMem fun ω he => h ⟨_,he⟩
  rwa [hh,measureReal_empty]

def rates (t a : ℝ) (n : ℕ) :=
  {h : ℝ | 0 ≤ h ∧ a/2 < cdf (n+1) (h*t) ∧ a/2 < 1-cdf n (h*t)}

theorem exact_coverage (X : Count μ (h*t)) (hh : 0 ≤ h) (ha : 0 ≤ a) :
    μ.real {ω | h ∉ rates t a (X.n ω)} ≤ a := by
  have hw : {ω | h ∉ rates t a (X.n ω)} ⊆ {ω | cdf (X.n ω+1) (h*t) ≤ a/2} ∪
      {ω | 1-cdf (X.n ω) (h*t) ≤ a/2} := by
    intro ω hw
    by_cases h₁ : a/2 < cdf (X.n ω+1) (h*t)
    · exact Or.inr (le_of_not_gt fun h₂ => hw ⟨hh,h₁,h₂⟩)
    exact Or.inl (le_of_not_gt h₁)
  have he := show 0 ≤ a/2 by positivity
  exact (measureReal_mono hw).trans ((measureReal_union_le ..).trans
    ((add_le_add (X.low_error he) (X.high_error he)).trans_eq (add_halves _)))

theorem rate_interval (ht : 0 ≤ t) (a : ℝ) (n : ℕ) : OrdConnected (rates t a n) := by
  refine ⟨fun x hx y hy k hk => ?_⟩
  have hk' := hx.1.trans hk.1
  refine ⟨hk',hy.2.1.trans_le (cdf_anti _ (mul_nonneg hk' ht)
    (mul_nonneg hy.1 ht) (mul_le_mul_of_nonneg_right hk.2 ht)),?_⟩
  exact hx.2.2.trans_le (sub_le_sub_left (cdf_anti _ (mul_nonneg hx.1 ht)
    (mul_nonneg hk' ht) (mul_le_mul_of_nonneg_right hk.1 ht)) _)



theorem variance (u : ℝ) : HasSum (fun n : ℕ => poisson u n * (n-u)^2) u := by
  have hh : HasSum (fun n : ℕ => poisson u n*n*(n-1)) (u*u) := by
    rw [←hasSum_nat_add_iff' 1,sum_range_one,Nat.cast_zero,mul_zero,zero_mul,sub_zero]
    refine ((poisson_mean u).mul_left u).congr_fun fun n => ?_
    dsimp
    rw [Nat.cast_add,Nat.cast_one,poisson_succ]
    ring
  have hs := (hh.add ((poisson_mean u).mul_right (1-2*u))).add
    ((poisson_sum u).mul_right (u^2))
  rw [show u*u+u*(1-2*u)+1*u^2=u by ring] at hs
  exact hs.congr_fun (fun _ => by ring)

theorem low_moment (hu : 0 ≤ u) {n : ℕ} (hn : (n:ℝ) ≤ u) :
    cdf (n+1) u * ((n:ℝ)-u)^2 ≤ u := by
  rw [cdf,sum_mul]
  refine (sum_le_sum (g:=fun i => poisson u i*((i:ℝ)-u)^2) (fun i hi => ?_)).trans
    (((variance u).summable.sum_le_tsum (Finset.range (n+1)) (fun k _ =>
      mul_nonneg (poisson_nn hu _) (sq_nonneg _))).trans_eq (variance u).tsum_eq)
  have he : (i:ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hi)
  exact mul_le_mul_of_nonneg_left (by nlinarith) (poisson_nn hu _)

theorem high_moment (hu : 0 ≤ u) {n : ℕ} (hn : u ≤ (n:ℝ)) :
    (1-cdf n u)*((n:ℝ)-u)^2 ≤ u := by
  have hs := (hasSum_nat_add_iff' n).mpr (variance u)
  have hh := ((hasSum_nat_add_iff' n).mpr (poisson_sum u)).mul_right (((n:ℝ)-u)^2)
  refine (hasSum_le ?_ hh hs).trans (sub_le_self _ (sum_nonneg fun i _ =>
    mul_nonneg (poisson_nn hu _) (sq_nonneg _)))
  intro k
  refine mul_le_mul_of_nonneg_left ?_ (poisson_nn hu _)
  rw [Nat.cast_add]
  nlinarith [Nat.cast_nonneg (α:=ℝ) k]

theorem width {n : ℕ} (ht : 0 ≤ t) (hx : h ∈ rates t a n) :
    a/2 * ((n:ℝ)-h*t)^2 ≤ h*t := by
  rcases le_total (n:ℝ) (h*t) with hn|hn
  · exact (mul_le_mul_of_nonneg_right hx.2.1.le (sq_nonneg _)).trans
      (low_moment (mul_nonneg hx.1 ht) hn)
  exact (mul_le_mul_of_nonneg_right hx.2.2.le (sq_nonneg _)).trans
    (high_moment (mul_nonneg hx.1 ht) hn)

omit [IsProbabilityMeasure μ] in
theorem discarded (X : Count μ (h*t)) (hl : exp (-(h*t)) ≤ a/2) :
    0 < μ.real {ω | X.n ω = 0} ∧ ∀ ω, X.n ω = 0 → h ∉ rates t a (X.n ω) := by
  refine ⟨by rw [X.mass];simp [poisson,exp_pos],fun ω hw hx => ?_⟩
  rw [hw] at hx
  exact (show a/2 < exp (-(h*t)) by simpa [cdf,poisson] using hx.2.1).not_ge hl



theorem pair_width {n : ℕ} (ht : 0 < t) (ha : 0 < a) {k : ℝ} (hh : h ∈ rates t a n)
    (hk : k ∈ rates t a n) : t*(a*(k-h)^2) ≤ 4*(k+h) := by
  apply (mul_le_mul_iff_left₀ ht).mp
  linarith only [width ht.le hh,width ht.le hk,
    mul_nonneg ha.le (sq_nonneg ((n:ℝ)-h*t+(n-k*t)))]

theorem contraction (ha : 0 < a) {ε : ℝ} (he : 0 < ε) (h : ℝ) :
    ∀ᶠ t : ℝ in atTop, ∀ n : ℕ, h ∈ rates t a n → rates t a n ⊆ Ioo (h-ε) (h+ε) := by
  have he' : 0 < a*ε^2 := by positivity
  filter_upwards [eventually_gt_atTop 0,
    (tendsto_id.atTop_mul_const he').eventually (eventually_gt_atTop (4*(h+ε+h)))]
    with t ht hu
  change 4*(h+ε+h) < t*(a*ε^2) at hu
  intro n hn k hk
  constructor
  · by_contra! h'
    have hw : h-ε ∈ rates t a n :=
      (rate_interval ht.le a n).out hk hn ⟨h',sub_le_self _ he.le⟩
    linarith [pair_width ht ha hn hw]
  by_contra! h'
  have hw : h+ε ∈ rates t a n :=
    (rate_interval ht.le a n).out hn hk ⟨le_add_of_nonneg_right he.le,h'⟩
  linarith [pair_width ht ha hn hw]

theorem paid_coverage (X : Count μ (h*t)) (hh : 0 ≤ h) (ha : 0 ≤ a) (A : Set Ω)
    (Y : Ω → ℕ) (hY : ∀ ω ∈ A, Y ω = X.n ω) :
    max 0 (μ.real A-a) ≤ μ.real {ω | ω ∈ A ∧ h ∈ rates t a (Y ω)} := by
  refine first_passage (exact_coverage X hh ha) (fun ω hw hω => ⟨hw,?_⟩)
  rw [hY _ hw]
  exact Classical.byContradiction hω

theorem shrink_gate {k K τ H a : ℝ} (hk : k < K) (hτ : 0 ≤ τ) (hH : τ < H)
    (ha : 0 < a) :
    ∀ᶠ t : ℝ in atTop, ∀ n m : ℕ, k ∈ rates t a n → K ∈ rates t a m →
      sSup (rates t a m)*τ+sSup (rates t a n)*(H-τ) < sInf (rates t a m)*H := by
  have hp := hτ.trans_lt hH
  let e := (K-k)*(H-τ)/(4*H)
  have he : 0 < e := div_pos (mul_pos (sub_pos.mpr hk) (sub_pos.mpr hH)) (by positivity)
  have he' : e*(4*H) = (K-k)*(H-τ) := div_mul_cancel₀ _ (by positivity)
  filter_upwards [contraction ha he k,contraction ha he K] with t hl hu
  intro n m hn hm
  have h₁ := csSup_le (show (rates t a n).Nonempty from ⟨_,hn⟩)
    (fun _ hx => (hl _ hn hx).2.le)
  have h₂ := csSup_le (show (rates t a m).Nonempty from ⟨_,hm⟩)
    (fun _ hx => (hu _ hm hx).2.le)
  have h₃ := le_csInf (show (rates t a m).Nonempty from ⟨_,hm⟩)
    (fun _ hx => (hu _ hm hx).1.le)
  linarith [mul_le_mul_of_nonneg_right h₁ (sub_nonneg.mpr hH.le),
    mul_le_mul_of_nonneg_right h₂ hτ,mul_le_mul_of_nonneg_right h₃ hp.le,mul_pos he hp]

end RenewableSelfRevision.Response

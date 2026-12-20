import RenewableSelfRevision.Spill.Law

/-! Conditional means from the finite path sums. The two eventual
quantifiers allow the required time to depend on capacity. -/
noncomputable section
namespace RenewableSelfRevision.Spill
open Markov Markov.Law Upper Filter Topology Real Finset
open scoped Classical
variable {S A V : Type*} [Fintype A] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (Q : Law S A) (service : ℝ → S → List A → Prop)
    (X : ℝ → S → List A → V)

def conditionalMean (B : ℝ) (i : S) (n : ℕ) :=
  (mass Q.weightPath i (service B i) n)⁻¹ •
    ∑ w ∈ histories A n, (if service B i w then Q.weightPath i w else 0) • X B i w

def meanLimit (x : V) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ B in atTop, ∀ᶠ n : ℕ in atTop, ∀ i,
    0 < mass Q.weightPath i (service B i) n ∧ ‖conditionalMean Q service X B i n - x‖ < δ

def locallyBounded : Prop :=
  ∀ᶠ B in atTop, ∃ K : ℝ, 0 ≤ K ∧ ∀ i w, 0 < w.length → Q.admissible i w →
    service B i w → ‖X B i w‖ ≤ K

theorem finite_mean_bound (B : ℝ) (i : S) (n : ℕ) (x : V) {a K : ℝ}
    (ha : 0 < a)
    (hx : ∀ w, w.length = n → Q.admissible i w → service B i w → ‖X B i w‖ ≤ K)
    (hp : 0 < mass Q.weightPath i (service B i) n) :
    let M := mass Q.weightPath i (service B i) n
    let T := mass Q.weightPath i (fun w => service B i w ∧ a ≤ ‖X B i w - x‖) n
    ‖conditionalMean Q service X B i n - x‖ ≤ a + (K + ‖x‖)*(T/M) := by
  intro M T
  let p := fun w => if service B i w then Q.weightPath i w else 0
  have he : conditionalMean Q service X B i n - x =
      M⁻¹ • ∑ w ∈ histories A n, p w • (X B i w - x) := by
    simp only [smul_sub,sum_sub_distrib,←sum_smul]
    change M⁻¹ • (∑ w ∈ histories A n, p w • X B i w) - x =
      M⁻¹ • (∑ w ∈ histories A n, p w • X B i w) - M⁻¹ • (M • x)
    rw [inv_smul_smul₀ (show M ≠ 0 from hp.ne')]
  have hu : ‖∑ w ∈ histories A n, p w • (X B i w - x)‖ ≤ a*M + (K+‖x‖)*T := by
    unfold M T mass
    rw [mul_sum,mul_sum,←sum_add_distrib]
    apply (norm_sum_le ..).trans
    apply sum_le_sum
    intro w hw
    have hz := Q.weightPath_nn i w
    by_cases hs : service B i w
    · simp only [p,if_pos hs,norm_smul,Real.norm_eq_abs,abs_of_nonneg hz]
      rcases hz.eq_or_lt with h|h
      · simp [←h]
      split
      · have hb := (norm_sub_le ..).trans
          (add_le_add_right (hx w ((mem_histories ..).mp hw) ((Q.weightPath_pos ..).mp h) hs) ‖x‖)
        rw [mul_comm (Q.weightPath i w)]
        exact le_add_of_nonneg_of_le (mul_nonneg ha.le hz) (mul_le_mul_of_nonneg_right hb hz)
      rename_i hl
      rw [mul_zero,add_zero,mul_comm (Q.weightPath i w)]
      exact mul_le_mul_of_nonneg_right (le_of_not_ge (fun h => hl ⟨hs,h⟩)) hz
    simp [p,hs]
  rw [he,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp)]
  exact (mul_le_mul_of_nonneg_left hu (inv_pos.mpr hp).le).trans_eq (by
    have h : 0 < M := hp
    field_simp; rfl)

theorem conditional_limit (x : V) (hb : locallyBounded Q service X)
    (he : ∀ δ : ℝ, 0 < δ →
      rare Q service (fun B i w => δ ≤ ‖X B i w - x‖)) :
    meanLimit Q service X x := by
  intro δ hδ
  obtain ⟨k,hk,h⟩ := conditional Q service (he _ (half_pos hδ))
  filter_upwards [h,hb,eventually_gt_atTop (0:ℝ)] with B ht hb' hp
  obtain ⟨K,hK,hh⟩ := hb'
  have hu : Tendsto (fun n : ℕ => (K+‖x‖)*exp (-(k*n/B^2))) atTop (𝓝 0) := by
    have hv := (tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_natCast_atTop_atTop.const_mul_atTop hk).atTop_div_const (sq_pos_of_pos hp))).const_mul
      (K+‖x‖)
    simpa only [mul_zero,Function.comp_def] using hv
  filter_upwards [ht,hu.eventually_lt_const (half_pos hδ),eventually_gt_atTop (0:ℕ)] with n hn hm ht i
  exact ⟨(hn i).1,(finite_mean_bound Q service X B i n x (half_pos hδ) (K:=K)
    (fun w hw => hh i w (hw.symm ▸ ht)) (hn i).1).trans_lt
    ((add_le_add_left (mul_le_mul_of_nonneg_left (hn i).2
      (add_nonneg hK (norm_nonneg x))) (δ/2)).trans_lt (show δ/2+(K+‖x‖)*exp (-(k*n/B^2)) < δ by linarith))⟩

theorem mean_unique (o : S) {x y : V}
    (h : meanLimit Q service X x) (g : meanLimit Q service X y) : x = y := by
  by_contra hn
  have ha := half_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hn))
  obtain ⟨B,hB,gB⟩ := ((h _ ha).and (g _ ha)).exists
  obtain ⟨n,h₁,h₂⟩ := (hB.and gB).exists
  have hu := norm_sub_le (conditionalMean Q service X B o n - y) (conditionalMean Q service X B o n - x)
  rw [sub_sub_sub_cancel_left] at hu
  linarith only [hu,(h₁ o).2,(h₂ o).2]

end RenewableSelfRevision.Spill

namespace RenewableSelfRevision.Spill
open Markov Markov.Law Upper Filter Topology Real Finset Coefficient
open scoped Classical
variable {S A E V : Type*} [Fintype S] [Fintype A]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (Q : Law S A) (Y : S → A → E)
  (service : ℝ → S → List A → Prop) (P : E →L[ℝ] V)

theorem mark_control :
    locallyBounded Q service (centeredMark Q Y P) := by
  obtain ⟨K,hK,h⟩ := finite_bound (fun p : S × A => ‖P (Y p.1 p.2)‖)
  have he (i a) : ‖P (Y i a)‖ ≤ K := (le_abs_self _).trans (h (i,a))
  filter_upwards [eventually_gt_atTop (0:ℝ)] with B hp
  refine ⟨B*K,by positivity,?_⟩
  intro i w hw _ _
  have hn : 0 < (w.length : ℝ) := by exact_mod_cast hw
  rw [centeredMark,norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos hp hn)]
  exact (mul_le_mul_of_nonneg_left (Lower.tail_charge Q Y P he i w)
    (div_pos hp hn).le).trans_eq (by field_simp)

variable {κ ι : Type*} [Fintype ι]
  (L : κ → S → A → List ℝ) (R : ι → S → A → List ℝ)
  (ℓ : ι → E →L[ℝ] ℝ) {D : Set (ι → ℝ)}
  {γ : ℝ} {e : ℝ → ℝ}
  (he : ∀ j i a, net (R j) i a = ℓ j (Y i a)) (hd : Joint.Geometry D γ)
  (hr : Joint.Readiness Q service L R D e)

include he hd hr in
omit [Fintype ι] in
theorem spill_control (j : ι) :
    locallyBounded Q service (scaled Q R j) := by
  filter_upwards [guard Q service L R hd hr,mark_control Q Y service (ℓ j),
    eventually_gt_atTop (0:ℝ)] with B hg hb hp
  obtain ⟨K,hK,hh⟩ := hb
  refine ⟨B*(2*B)+K,by positivity,?_⟩
  intro i w hw ha hs
  have hn : 1 ≤ (w.length : ℝ) := by exact_mod_cast (show 1 ≤ w.length from hw)
  have hu := mul_le_mul_of_nonneg_left (hg i w ha hs j).2 hp.le
  have hl := hh i w hw ha hs
  rw [centeredMark,smul_eq_mul,Real.norm_eq_abs,div_mul_eq_mul_div] at hl
  have ht := (div_le_self (mul_nonneg hp.le (hg i w ha hs j).1) hn).trans hu
  rw [lossless Q Y R ℓ he,mul_add,add_div] at ht
  rw [Real.norm_eq_abs,scaled,abs_of_nonneg (div_nonneg
    (mul_nonneg hp.le (show 0 ≤ counter Q R j i w from excess_nn ..)) (by positivity))]
  linarith only [ht,(abs_le.mp hl).1]

end RenewableSelfRevision.Spill

namespace RenewableSelfRevision.Spill.Physical
open Markov Markov.Law Coefficient Joint Transport Filter Topology Reserve Routed
open scoped Classical
variable {S A V m : Type*} [Fintype S] [Nonempty S] [Fintype A] [Fintype V] [Fintype m]
    (M : Perron.Block S A) (J : S → A → Vec m) (t : Vec m →L[ℝ] ℝ)
    (R : Routes (law M J t) V) (o : S)
    (check : Observations R o) (test : ℝ → Set (State R o)) (D : Set (State R o))
    {γ : ℝ} {e : ℝ → ℝ}
    (hcut : R.Cut) (hmean : ∀ l, Routed.load R o l ≤ 0)
    (hg : Geometry D γ) (ht : Approximation R o test D e)

include hcut hmean hg ht in
theorem physical_means :
    let Q := R.lifted o
    let pass := service R o check test
    meanLimit Q pass (deviation M J t R o) (-shift M J t R o D hg) ∧
    ∀ j, meanLimit Q pass (scaled Q (critical R o) j) (rejected M J t R o D hg j) := by
  intro Q pass
  have hh {δ : ℝ} (hd : 0 < δ) := physical_rare M J t R o check test D hcut hmean hg ht hd
  constructor
  · apply conditional_limit
    · filter_upwards [mark_control Q (obs M J t R o) pass
        (signal (CriticalLine R o) m)] with B hb
      obtain ⟨K,hK,hs⟩ := hb
      refine ⟨K,hK,fun i w hw ha hf => ?_⟩
      have hu := hs i w hw ha hf
      rw [centeredMark,actual_mark M J t R o i w ha] at hu
      exact hu
    intro δ hδ
    apply smaller Q pass (hh hδ)
    filter_upwards with B
    filter_upwards with n i w _ _ _ h
    exact Or.inl (by rwa [sub_neg_eq_add] at h)
  intro j
  apply conditional_limit
  · exact spill_control Q (obs M J t R o) pass (surplus R o) (critical R o)
      (resource m) (fun _ _ _ => rfl) hg (bracket R o check test D hcut hmean ht) j
  intro δ hδ
  apply smaller Q pass (hh hδ)
  filter_upwards with B
  filter_upwards with n i w _ _ _ h
  exact Or.inr ⟨j,h⟩

include hcut hmean hg ht in
/-- The extra leading coefficient is positive precisely when the
unwindowed, scaled conditional mean of the centered mark is nonzero. -/
theorem physical_mean_test :
    reference M J t R o D < coefficient M J t R o D ↔
      ∃ x, x ≠ 0 ∧ meanLimit (R.lifted o) (service R o check test)
        (deviation M J t R o) x := by
  have hh := (physical_means M J t R o check test D hcut hmean hg ht).1
  obtain ⟨hn,he⟩ := physical_zero M J t R o D hg
  constructor
  · intro h
    exact ⟨_,neg_ne_zero.mpr (mt he.mpr (ne_of_gt h)),hh⟩
  rintro ⟨x,hx,h⟩
  have hu := mean_unique _ _ _ (R.start o) h hh
  exact lt_of_le_of_ne (sub_nonneg.mp hn) fun hf => hx (by rw [hu,he.mp hf.symm,neg_zero])

end RenewableSelfRevision.Spill.Physical



namespace RenewableSelfRevision.Spill
open Markov Markov.Law Upper Filter Topology Coefficient Multiplier
open scoped Classical
variable {κ ι E V S A : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι] [Fintype A]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
  (X : E →L[ℝ] (κ → ℝ)) (L : (ι → ℝ) →L[ℝ] E) (P : E →L[ℝ] V)
  (D : Set (κ → ℝ)) {γ : ℝ} (hd : Joint.Geometry D γ)
  (Q : Law S A) (service : ℝ → S → List A → Prop)
  (Z : κ → ℝ → S → List A → ℝ)

def detected : Prop :=
  ∃ s : support (load X L), (∀ j, meanLimit Q service (Z j) (s.val j)) ∧
    (prices L P).adjoint (load X L (Trace.solve (load X L) s)) ≠ 0

include hd in
theorem detect_mean (o : S) (h : ∀ j, meanLimit Q service (Z j) (spill X D L hd j)) :
    projected X D L P hd ≠ 0 ↔ detected X L P Q service Z := by
  let s : support (load X L) := ⟨spill X D L hd,supported X D L hd⟩
  constructor
  · intro hn
    exact ⟨s,h,hn⟩
  rintro ⟨u,hu,h₀⟩
  have hs : u = s := by
    apply Subtype.ext
    ext j
    exact mean_unique _ _ _ o (hu j) (h j)
  rw [hs] at h₀
  exact h₀

section
variable {M N E' J : Type*} [Fintype M] [Fintype N] [Fintype J]
  [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E']
  (q : Law M N) (o : M) (Y : M → N → E') (l : J → E' →L[ℝ] ℝ)
  (p : E' →L[ℝ] V) (service' : ℝ → M → List N → Prop) (Z' : J → ℝ → M → List N → ℝ)
  {G : Set (J → ℝ)} (hg : Joint.Geometry G γ)

def predicted :=
  detected (ContinuousLinearMap.pi l) (Lower.lawMap q o Y) p q service' Z'

include hg in
theorem predict (h : ∀ j, meanLimit q service' (Z' j) (expectedLoss q o Y l hg j)) :
    target q o Y l p hg ≠ 0 ↔ predicted q o Y l p service' Z' :=
  detect_mean (ContinuousLinearMap.pi l) (Lower.lawMap q o Y) p G hg q service' Z' o h

end

end RenewableSelfRevision.Spill

namespace RenewableSelfRevision.Spill.Physical
open Markov Markov.Law Coefficient Joint Transport Filter Topology Reserve Routed
open scoped Classical
variable {S A V m : Type*} [Fintype S] [Nonempty S] [Fintype A] [Fintype V] [Fintype m]
    (M : Perron.Block S A) (J : S → A → Vec m) (t : Vec m →L[ℝ] ℝ)
    (R : Routes (law M J t) V) (o : S)
    (check : Observations R o) (test : ℝ → Set (State R o)) (D : Set (State R o))
    {γ : ℝ} {e : ℝ → ℝ}
    (hcut : R.Cut) (hmean : ∀ l, Routed.load R o l ≤ 0)
    (hg : Geometry D γ) (ht : Approximation R o test D e)

include hcut hmean hg ht in
/-- Test the measured mean of each overflow coordinate using the
cross-covariance and the inverse of the use Gram matrix on its range. -/
theorem physical_spill_test :
    reference M J t R o D < coefficient M J t R o D ↔
      predicted (R.lifted o) (R.start o) (obs M J t R o) (resource m)
        (signal (CriticalLine R o) m) (service R o check test)
        (scaled (R.lifted o) (critical R o)) := by
  have hh := (physical_means M J t R o check test D hcut hmean hg ht).2
  obtain ⟨hn,he⟩ := physical_zero M J t R o D hg
  refine Iff.trans ?_ (predict (R.lifted o) (R.start o) (obs M J t R o) (resource m)
    (signal (CriticalLine R o) m) (service R o check test)
    (scaled (R.lifted o) (critical R o)) hg hh)
  change _ ↔ shift M J t R o D hg ≠ 0
  exact ⟨fun h => mt he.mpr (ne_of_gt h),
    fun h => lt_of_le_of_ne (sub_nonneg.mp hn) fun hf => h (he.mp hf.symm)⟩

end RenewableSelfRevision.Spill.Physical

import RenewableSelfRevision.Hardware.Patterns
import RenewableSelfRevision.Hardware.Coverage

open Set Real MeasureTheory Filter Topology Finset
open scoped Classical
noncomputable section
namespace RenewableSelfRevision.Hardware

variable {Ω I J : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [Fintype I] (A : I → Set Ω)

/-- Only incident counts in distinct cells are used for the pair
estimate. No independence of shapes, adhesions or later histories. -/
theorem incident (M : Marks J μ) (T : I → Finset J) {m i : ℕ} {x : ℝ} (hx : 0 ≤ x)
    (hd : ∀ j k, j ≠ k → Disjoint (T j) (T k)) (ht : ∀ j, (T j).card ≤ m)
    (hu : ∀ j u, u ∈ T j → μ.real (M.hit u) ≤ x)
    (ha : ∀ j, A j ⊆ M.needed (T j) i) (hm : ∀ j, MeasurableSet (A j)) :
    let t := (Fintype.card I:ℝ)*x^i
    let D : ℝ := m.choose i
    mean μ A ≤ D*t ∧
    (mean μ A)^2 ≤ μ.real (⋃ j, A j)*(mean μ A + D^2*t^2) ∧
    μ.real (⋃ j, A j) ≤ min 1 (mean μ A) := by
  intro t D
  have hp (j k : I) (h : j ≠ k) : μ.real (A j ∩ A k) ≤ (D*x^i)^2 := by
    refine M.two_regions (ht j) (ht k) (hd j k h) hx ?_ (ha j) (ha k)
    intro u hh
    exact (mem_union.mp hh).elim (hu j u) (hu k u)
  have he := factorial μ A (sq_nonneg _) hp hm
  rw [show (Fintype.card I:ℝ)^2 * (D*x^i)^2 = D^2*t^2 by unfold t;ring] at he
  refine ⟨?_,he⟩
  unfold mean
  refine (sum_le_sum (s:=univ) (fun j _ => (measureReal_mono (ha j)).trans
    (M.upper_cells (ht j) i hx (hu j)))).trans_eq ?_
  rw [sum_const,card_univ,nsmul_eq_mul]
  unfold t D;ring

theorem onset {b C D t P Z : ℝ} (hb : 0 < b) (hC : 0 < C) (ht : 0 < t)
    (hl : b*t ≤ Z) (hu : Z ≤ C*t) (hp : 0 ≤ P)
    (hm : Z^2 ≤ P*(Z+D^2*t^2)) (h : P ≤ min 1 Z) :
    b^2/(C+D^2)*min 1 t ≤ b^2*t/(C+D^2*t) ∧
    b^2*t/(C+D^2*t) ≤ P ∧ P ≤ min 1 (C*t) := by
  have hz : (b*t)^2 ≤ P*(C*t+D^2*t^2) :=
    (pow_le_pow_left₀ (by positivity) hl 2).trans (hm.trans
      (mul_le_mul_of_nonneg_left (add_le_add_right hu _) hp))
  refine ⟨?_,(div_le_iff₀ (by positivity)).mpr ?_,h.trans (min_le_min_left _ hu)⟩
  · rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity)]
    rcases le_total t 1 with h'|h'
    · rw [min_eq_right h']
      exact mul_le_mul_of_nonneg_left (by nlinarith [mul_le_of_le_one_right (sq_nonneg D) h']) (by positivity)
    rw [min_eq_left h']
    linarith [mul_le_mul_of_nonneg_left h' (show 0 ≤ b^2*C by positivity)]
  exact (mul_le_mul_iff_left₀ ht).mp (by linarith)

theorem each {b C D x : ℝ} {i : ℕ} (hn : 0 < Fintype.card I)
    (hx : 0 < x) (hb : 0 < b) (hc : 0 < C)
    (hl : ∀ j, μ.real (A j) ∈ Icc (b*x^i) (C*x^i))
    (hm : (mean μ A)^2 ≤ μ.real (⋃ j, A j)*(mean μ A+D^2*((Fintype.card I:ℝ)*x^i)^2)) :
    let t := (Fintype.card I:ℝ)*x^i
    b^2/(C+D^2)*min 1 t ≤ μ.real (⋃ j, A j) ∧
    μ.real (⋃ j, A j) ≤ min 1 (C*t) := by
  intro t
  have h (z : ℝ) : z*t = ∑ _j : I, z*x^i := by simp [t];ring
  have he := onset hb hc (show 0 < t by unfold t;positivity)
    (show b*t ≤ mean μ A by rw [h];exact sum_le_sum fun j _ => (hl j).1)
    (show mean μ A ≤ C*t by rw [h];exact sum_le_sum fun j _ => (hl j).2)
    measureReal_nonneg hm (le_min measureReal_le_one (measureReal_iUnion_fintype_le A))
  exact ⟨he.1.trans he.2.1,he.2.2⟩

theorem weakened {k c g t : ℝ} (hc : 0 ≤ c) (hk : c/2 ≤ k) (ht : 0 ≤ t)
    (hg : g*c/2 ≤ 1) :
    c/2*(1-exp (-(g*t*c/2))) ≤ k*min 1 t := by
  apply le_trans _ (mul_le_mul_of_nonneg_right hk (le_min zero_le_one ht))
  refine mul_le_mul_of_nonneg_left (le_min (sub_le_self _ (exp_pos _).le) ?_) (by positivity)
  linarith [add_one_le_exp (-(g*t*c/2)),mul_le_mul_of_nonneg_right hg ht]



/-- Z is mean success count. Q is the sum of probabilities of the
minimal deposition patterns. Includes Q=0 and zero success at some n. -/
theorem critical_test {P Z Q R : ℕ → ℝ} {a D : ℝ} (ha : 0 < a) (hd : 0 < D)
    (hr : Tendsto R atTop (𝓝 0)) (hq : ∀ᶠ n in atTop, 0 ≤ Q n)
    (h : ∀ᶠ n in atTop, P n ∈ Icc (0:ℝ) 1 ∧ a*Q n ≤ Z n ∧ Z n ≤ Q n + R n ∧
      Z n ≤ D ∧ Z n^2 ≤ P n * (Z n+D^2) ∧ P n ≤ Z n) :
    0 < liminf P atTop ↔ 0 < liminf Q atTop := by
  constructor
  · intro hp
    obtain ⟨b,hb,hb'⟩ := exists_between hp
    have hu : ∀ᶠ n in atTop, Q n ≤ D/a := by
      filter_upwards [h] with n hn
      rw [le_div_iff₀ ha,mul_comm]
      exact hn.2.1.trans hn.2.2.2.1
    refine (show 0 < b/2 by positivity).trans_le
      (le_liminf_of_le (isBoundedUnder_of_eventually_le hu).isCoboundedUnder_ge ?_)
    filter_upwards [h,hr.eventually (gt_mem_nhds (show 0 < b/2 by positivity)),
      eventually_lt_of_lt_liminf hb' (isBoundedUnder_of_eventually_ge
        (h.mono fun _ hh => hh.1.1))] with n hn he hb
    linarith [hn.2.2.1,hn.2.2.2.2.2]
  intro hp
  obtain ⟨b,hb,hb'⟩ := exists_between hp
  have he : ∀ᶠ n in atTop, (a*b)^2/(D+D^2) ≤ P n := by
    filter_upwards [h,eventually_lt_of_lt_liminf hb' (isBoundedUnder_of_eventually_ge hq)]
      with n hn hb'
    obtain ⟨h0,h1,_,h2,h3,_⟩ := hn
    rw [div_le_iff₀ (by positivity)]
    exact (pow_le_pow_left₀ (by positivity)
      ((mul_le_mul_of_nonneg_left hb'.le ha.le).trans h1) 2).trans (h3.trans
        (mul_le_mul_of_nonneg_left (add_le_add_right h2 _) h0.1))
  exact (show 0 < (a*b)^2/(D+D^2) by positivity).trans_le
    (le_liminf_of_le (isBoundedUnder_of_eventually_le
      (h.mono fun _ hh => hh.1.2)).isCoboundedUnder_ge he)

theorem remainder {i : ℕ} (hi : 0 < i) (m u : ℝ) :
    Tendsto (fun n : ℕ => (n:ℝ)*(m*(u*(n:ℝ)^(-(1/(i:ℝ)))))^(i+1)/(i+1).factorial)
      atTop (𝓝 0) := by
  have ht := tendsto_rpow_neg_atTop (show 0 < 1/(i:ℝ) by positivity)
  have he := (ht.comp tendsto_natCast_atTop_atTop).const_mul ((m*u)^i*(m*u)/(i+1).factorial)
  rw [mul_zero] at he
  refine he.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  dsimp only [Function.comp_apply]
  rw [←mul_assoc m,pow_succ,←mul_assoc (n:ℝ),Scale.exponent hi hn]
  ring

end RenewableSelfRevision.Hardware

import RenewableSelfRevision.Order.Lower

/-!
# An inverse-square lower bound for the cost

One critical line suffices. Endpoint solvency alone forces every complete
segment of that line's net debits to fit the budget, even with arbitrary
spills and within-edge transfer order. Large positive displacements then
exclude a fixed fraction of histories in each block.
-/

noncomputable section
namespace RenewableSelfRevision.Order
open Markov Markov.Law MeasureTheory Filter Set Topology Reserve Real
open scoped Classical

variable {S A ι : Type*} [Fintype A] (Q : Law S A) (X : S → A → ℝ)
  {B p : ℝ} {i : S} {w : List A}

def boundedSegments (B : ℝ) (i : S) (w : List A) :=
  ∀ u v t, w = u ++ v ++ t → Q.accumulated X (Q.last i u) v ≤ B

theorem endpoints_segments (R : ι → S → A → List ℝ) (j : ι) (hB : 0 < B)
    (h : Q.endpoints R (inRegion (box ι 1) B) 0 i w) :
    boundedSegments Q (net (R j)) B i w := by
  intro u v t he
  obtain ⟨g,hg,hx⟩ := h (u++v) t he
  have hh : run 0 (Q.book (R j) i (u++v)) ≤ B :=
    (hx j).trans_le (mul_le_of_le_one_right hB.le (hg j).2)
  rw [← book_sum]
  exact ((run_le le_rfl _ B).mp hh).2 _ _ (book_append ..)

theorem prob_disjoint (n : ℕ) (i : S) (P R : List A → Prop) (h : ∀ w, P w → ¬R w) :
    Q.probability n i P + Q.probability n i R ≤ 1 := by
  unfold probability
  rw [← expect_add]
  refine le_trans (Q.expect_mono (fun w _ => ?_)) (Q.expect_const n i (1:ℝ)).le
  by_cases hp : P w
  · simp [hp,h w hp]
  · simp only [hp,if_false,zero_add]
    split_ifs <;> simp

theorem prob_iterate_upper {m n : ℕ} {P R : List A → Prop}
    (h : ∀ u, u.length = m → Q.probability n (Q.last i u) (fun w => R (u++w)) ≤
      (if P u then p else 0)) :
    Q.probability (m+n) i R ≤ Q.probability m i P * p := by
  unfold probability
  rw [expect_split]
  unfold expect
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun u hu => ?_
  simp only [smul_eq_mul,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Q.weightPath_nn i u)
  have hh := h u ((mem_histories _ _).mp hu)
  simp only [ite_mul,one_mul,zero_mul]
  exact hh

theorem blocks_upper {N : ℕ} (hp : 0 ≤ p)
    (h : ∀ i, Q.probability N i (fun v => Q.accumulated X i v ≤ B) ≤ p)
    (k n : ℕ) (hn : k*N ≤ n) (i : S) :
    Q.probability n i (boundedSegments Q X B i) ≤ p^k := by
  induction k generalizing n i with
  | zero => simpa only [pow_zero] using prob_le_one Q n i _
  | succ k ih =>
    rw [Nat.succ_mul, Nat.add_comm] at hn
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_add_right_le hn)
    have hm := Nat.le_of_add_le_add_left hn
    rw [pow_succ']
    refine le_trans (prob_iterate_upper Q ?_)
      (mul_le_mul_of_nonneg_right (h i) (pow_nonneg hp k))
    intro u _
    split_ifs with hu
    · refine le_trans (Q.probability_mono ?_) (ih m hm (Q.last i u))
      intro w _ hw a b c e
      rw [← last_append]
      exact hw (u++a) b c (by simp [e])
    · refine le_trans (Q.expect_mono ?_) (Q.expect_const m (Q.last i u) (0:ℝ)).le
      intro w _
      split_ifs with hw
      · exact (hu (hw [] u w rfl)).elim
      · exact le_rfl

theorem upper_scale (hB : 2 ≤ B) (hp : 0 < p) (hp' : p < 1)
    {n : ℕ} (hn : horizon 1 B ≤ n) :
    p^(n / horizon 1 B) ≤ exp (n * (-(-log p / 2) / B^2)) := by
  let N := horizon 1 B
  let k := n/N
  have hN : 0 < N := (horizon_large hB).2
  have hk : 1 ≤ k := (Nat.le_div_iff_mul_le hN).mpr (by simpa using hn)
  have hn' : n < (k+1)*N := (Nat.div_lt_iff_lt_mul hN).mp (Nat.lt_succ_self k)
  have h₁ : (n : ℝ) ≤ (k+k:ℝ)*N := by
    exact_mod_cast hn'.le.trans (Nat.mul_le_mul_right N (Nat.add_le_add_left hk k))
  have h₂ : (N:ℝ) ≤ B^2 := by simpa [N,horizon] using Nat.floor_le (sq_nonneg B)
  have h₃ : (n:ℝ) ≤ (k+k:ℝ)*B^2 :=
    h₁.trans (mul_le_mul_of_nonneg_left h₂ (by positivity))
  rw [← log_le_iff_le_exp (pow_pos hp _),log_pow,← mul_div_assoc]
  apply (le_div_iff₀ (sq_pos_of_pos (by linarith : 0 < B))).mpr
  linarith only [mul_le_mul_of_nonpos_right h₃ (log_neg hp hp').le]

variable {E : Type*} [Fintype S] [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (o : S) (Y : S → A → E)
    (R : ι → S → A → List ℝ) (ℓ : ι → E →L[ℝ] ℝ)
    {j : ι}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Fintype ι] in
theorem cycle_direction (he : ∀ i a, net (R j) i a = ℓ j (Y i a))
    (ha : Q.admissible i w) (hc : Q.last i w = i)
    (hp : 0 < Q.accumulated (net (R j)) i w) :
    ∃ x ∈ carrier Q o (Q.correct o Y), 0 < ℓ j x := by
  refine ⟨_,path_mem Q o _ ha,?_⟩
  rwa [Q.no_endpoint_charge o Y i w hc,← Q.read_total Y (ℓ j) he]

theorem rejection (hy : Q.center o (Q.row Y) = 0)
    (he : ∀ i a, net (R j) i a = ℓ j (Y i a))
    (hv : ∃ x ∈ carrier Q o (Q.correct o Y), 0 < ℓ j x) :
    ∃ q : ℝ, 0 < q ∧ q < 1 ∧ ∀ᶠ B : ℝ in atTop, ∀ i,
      Q.probability (horizon 1 B) i (fun v => Q.accumulated (net (R j)) i v ≤ B) ≤ q := by
  obtain ⟨K,hK⟩ := Q.finite_channels o Y R ℓ
  obtain ⟨x,hx,hx'⟩ := hv
  let U := {z | 2 < ℓ j z}
  have hu : IsOpen U := isOpen_lt continuous_const (ℓ j).continuous
  have hu' : (3 / ℓ j x) • x ∈ U := by
    change 2 < ℓ j _
    rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ hx'.ne']
    norm_num
  obtain ⟨p,hp,hp',h⟩ := final_open Q o (Q.correct_centered o hy) hK.line hu
    ((carrier Q o _).smul_mem _ hx) hu'
  refine ⟨1-p,sub_pos.mpr hp',sub_lt_self _ hp,?_⟩
  filter_upwards [h,eventually_ge_atTop (2*K),eventually_gt_atTop (0:ℝ)] with B hb hk hB
  intro i
  rw [le_sub_iff_add_le]
  refine le_trans (add_le_add le_rfl (hb i)) (prob_disjoint Q _ _ _ _ ?_)
  intro w hw hu
  change 2 < ℓ j (B⁻¹ • Q.accumulated (Q.correct o Y) i w) at hu
  rw [map_smul,smul_eq_mul,lt_inv_mul_iff₀ hB] at hu
  rw [Q.read_total Y (ℓ j) he] at hw
  linarith only [hu,hw,hk,(abs_le.mp (corrector_error Q R ℓ o Y hK j i w)).2]

variable {F : ℝ → ℝ → S → List A → Prop}

/-- Only one projected direction needs nonzero variance, and that line alone
can furnish the necessary solvency test. -/
theorem inverse_upper (hy : Q.center o (Q.row Y) = 0)
    (he : ∀ i a, net (R j) i a = ℓ j (Y i a))
    (hv : ∃ x ∈ carrier Q o (Q.correct o Y), 0 < ℓ j x)
    (hf : ∀ᶠ B in atTop, ∀ ε : ℝ, 0 < ε → ∀ i w, Q.admissible i w → F B ε i w →
      boundedSegments Q (net (R j)) B i w) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ B in atTop, ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ i,
      Q.probability n i (F B ε i) ≤ exp (n * (-a / B^2)) := by
  obtain ⟨q,hq,hq',hr⟩ := rejection Q o Y R ℓ hy he hv
  refine ⟨-log q / 2,half_pos (neg_pos.mpr (log_neg hq hq')),?_⟩
  filter_upwards [hr,hf,eventually_ge_atTop (2:ℝ)] with B hb hf' hB
  intro ε hε
  filter_upwards [eventually_ge_atTop (horizon 1 B)] with n hn
  intro i
  exact le_trans (prob_supported Q (fun w _ ha => hf' ε hε i w ha))
    ((blocks_upper Q _ hq.le hb _ n (Nat.div_mul_le_self n (horizon 1 B)) i).trans
      (upper_scale hB hq hq' hn))

end RenewableSelfRevision.Order

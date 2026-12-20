import RenewableSelfRevision.Supply.Wall

noncomputable section
namespace RenewableSelfRevision.Supply.Lane
open Finset Matrix Sparse Filter Topology
open scoped Classical
variable {S : Type*} [Fintype S] (D : Lane S) {L : ℝ}

theorem induction_test (hL : ∀ i, L ≤ (D.K *ᵥ 1) i) (hd : 0 ≤ D.d 0)
    (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n) (h0 : a 0 ≤ L-D.b)
    (hs : ∀ n i, D.b*a (n+1) ≤
      ((1-D.u)*D.b+D.u*D.q*L)*a n-D.b*(D.d n i-D.d (n+1) i))
    (n : ℕ) :
    (∀ i j, i ≤ j → j ≤ D.M → D.greedy n i ≤ D.greedy n j) ∧
    ∀ h, 0 < h → h ≤ D.M → ∀ i, D.b^n*a n ≤ D.gain n h i := by
  induction n with
  | zero =>
    refine ⟨fun _ _ _ _ => le_rfl,?_⟩
    intro h hh hm i
    have hu (j : ℕ) : D.fill (D.greedy 0) j = 1 := by ext; simp [fill,greedy]
    rw [gain_eq _ hh,hu,hu,pow_zero,one_mul,one_mul,Pi.one_apply,mul_one]
    exact h0.trans (sub_le_sub_right ((hL i).trans (le_add_of_nonneg_right (hd i))) _)
  | succ n ih =>
    let z := D.b^n*a n
    have hz : 0 ≤ z := mul_nonneg (pow_pos D.hb _).le (ha n)
    have hnn (h : ℕ) (hm : h ≤ D.M) : 0 ≤ D.gain n h := by
      rcases (Nat.zero_le h).eq_or_lt with he|hh
      · rw [←he,gain_zero]
      exact fun i => hz.trans (ih.2 _ hh hm i)
    refine ⟨D.monotone_greedy _ ih.1 hnn,?_⟩
    intro h hh hm i
    have he : z ≤ D.fill (D.gain n) h i := by
      rw [fill]
      have h' := ih.2 h hh hm i
      have h'' := ih.2 (min D.M (h+1)) (by omega) (by omega) i
      rw [show z=(1-D.q)*z+D.q*z by ring]
      exact add_le_add (mul_le_mul_of_nonneg_left h' (sub_nonneg.mpr D.hq.2))
        (mul_le_mul_of_nonneg_left h'' D.hq.1)
    have hf : (D.q*z) • (1:S → ℝ) ≤ D.fill (D.gain n) (h-1) := by
      intro j
      rw [fill,Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one,Nat.sub_add_cancel hh,
        min_eq_right hm]
      exact (mul_le_mul_of_nonneg_left (ih.2 _ hh hm j) D.hq.1).trans
        (le_add_of_nonneg_left (mul_nonneg (sub_nonneg.mpr D.hq.2) (hnn _ (by omega) j)))
    have hh' := monotone_vec D.nn hf i
    rw [mulVec_smul,Pi.smul_apply,smul_eq_mul] at hh'
    have hK := (mul_le_mul_of_nonneg_left (hL i) (mul_nonneg D.hq.1 hz)).trans hh'
    have hw : 0 ≤ D.correction (D.fill (D.greedy n)) h i := by
      rw [correction]
      split
      · exact mul_nonneg D.hq.1 (vec_nn D.nn (sub_nonneg.mpr
          (D.fill_mono ih.1 (Nat.sub_le _ _) le_rfl)) i)
      · exact le_rfl
    rw [wall _ n hh hm]
    refine le_trans ?_ (le_add_of_nonneg_right (mul_nonneg D.hb.le hw))
    refine le_trans ?_ (sub_le_sub_right (add_le_add (mul_le_mul_of_nonneg_left he
      (mul_nonneg (sub_nonneg.mpr D.hu.2) D.hb.le)) (mul_le_mul_of_nonneg_left hK D.hu.1)) _)
    unfold z
    rw [pow_succ]
    linarith only [mul_le_mul_of_nonneg_left (hs n i) (pow_pos D.hb n).le]

theorem constant_case (hL : ∀ i, L ≤ (D.K *ᵥ 1) i) (hb : D.b ≤ L) (hd : 0 ≤ D.d 0)
    (h : ∀ n, D.d n = D.d 0) : ∀ n h, h ≤ D.M → 0 ≤ D.gain n h := by
  have he := D.induction_test hL hd (fun _ => 0) (fun _ => le_rfl)
    (sub_nonneg.mpr hb) (fun n i => by rw [h n,h (n+1)]; simp)
  intro n j hj
  rcases (Nat.zero_le j).eq_or_lt with e|hh
  · rw [←e,gain_zero]
  exact fun i => by simpa using (he n).2 j hh hj i

theorem variation (hL : ∀ i, L ≤ (D.K *ᵥ 1) i) (hb : D.b ≤ D.q*L)
    (hd : 0 ≤ D.d 0) (V : ℕ → ℝ)
    (hv : ∀ n i, D.d n i-D.d (n+1) i ≤ V n)
    (hV : ∀ n, ∑ j ∈ range n, V j ≤ L-D.b) :
    ∀ n h, h ≤ D.M → 0 ≤ D.gain n h := by
  let a := fun n => L-D.b-∑ j ∈ range n, V j
  have ha (n : ℕ) : 0 ≤ a n := sub_nonneg.mpr (hV n)
  have he : ∀ n i, D.b*a (n+1) ≤
      ((1-D.u)*D.b+D.u*D.q*L)*a n-D.b*(D.d n i-D.d (n+1) i) := by
    intro n i
    rw [show a (n+1)=a n-V n by simp [a,sum_range_succ,sub_sub,add_assoc]]
    linarith only [mul_le_mul_of_nonneg_left (hv n i) D.hb.le,
      mul_nonneg (mul_nonneg D.hu.1 (sub_nonneg.mpr hb)) (ha n)]
  intro n j hj i
  rcases (Nat.zero_le j).eq_or_lt with e|hh
  · rw [←e,gain_zero]
  exact (mul_nonneg (pow_pos D.hb n).le (ha n)).trans
    ((D.induction_test hL hd a ha (by simp [a]) he n).2 j hh hj i)

end RenewableSelfRevision.Supply.Lane

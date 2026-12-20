import RenewableSelfRevision.Supply.Bellman

noncomputable section
namespace RenewableSelfRevision.Supply.Lane
open Matrix Sparse Filter Topology
open scoped Classical
variable {S : Type} [Fintype S] (D : Lane S)

theorem no_receipts (hq : D.q = 0) (hb : D.b ≤ 1) (hn : ∀ i n, 0 ≤ D.d n i)
    (ht : ∀ i n, (D.K *ᵥ 1) i + D.d n i ≤ 1) (n h : ℕ) (i : S) :
    D.optimal n h i ≤ D.b^(n-h) := by
  induction n generalizing h i with
  | zero => simp [optimal]
  | succ n ih =>
    have hu := D.hu
    have hh := D.hb
    let a := D.b^(n+1-h)
    have h1 : D.bypass (D.optimal n) h i ≤ a := by
      simp only [bypass,fill,hq,sub_zero,one_mul,zero_mul,add_zero]
      refine (mul_le_mul_of_nonneg_left (ih h i) hh.le).trans ?_
      rw [←pow_succ']
      exact pow_le_pow_of_le_one hh.le hb (by omega)
    have h2 : D.offerValue n (D.optimal n) h i ≤ a := by
      rw [offerValue]
      split
      · exact h1
      have hh' : D.fill (D.optimal n) (h-1) ≤ a • 1 := by
        intro j
        simp only [fill,hq,sub_zero,one_mul,zero_mul,add_zero,Pi.smul_apply,Pi.one_apply,
          smul_eq_mul,mul_one]
        exact (ih (h-1) j).trans (pow_le_pow_of_le_one hh.le hb (by omega))
      have hc := monotone_vec D.nn hh' i
      rw [mulVec_smul,Pi.smul_apply,smul_eq_mul] at hc
      have hp : D.b^n ≤ a := pow_le_pow_of_le_one hh.le hb (by omega)
      have ha := mul_le_mul_of_nonneg_left (ht i n) ((pow_pos hh n).le.trans hp)
      rw [draw]
      linarith [mul_le_mul_of_nonneg_right hp (hn i n)]
    rw [optimal]
    exact (add_le_add (mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hu.2))
      (mul_le_mul_of_nonneg_left (max_le h1 h2) hu.1)).trans_eq (by unfold a; ring)

theorem early_gap (hu : D.u = 1) (hq : D.q = 0) (hd : D.d 1 = 0) (i : S) :
    D.bypass (D.greedy 1) 1 i = D.b*((D.K *ᵥ 1) i+D.d 0 i) ∧
    D.greedy 2 1 i = D.b*(D.K *ᵥ 1) i := by
  have hh (j : S) : D.greedy 1 0 j = D.b := by
    simp [greedy,hu,hq,bypass,fill,offerValue]
  have hw (j : S) : D.greedy 1 1 j = (D.K *ᵥ 1) j + D.d 0 j := by
    simp [greedy,hu,hq,bypass,fill,offerValue,draw,mulVec,dotProduct]
  constructor
  · simp [bypass,fill,hq,hw]
  rw [show 2=1+1 by rfl,greedy,hu]
  have he : D.fill (D.greedy 1) 0 = D.b • 1 := by funext; simp [fill,hq,hh]
  simp [offerValue,draw,he,hd,mulVec_smul]

theorem detrimental (hu : D.u = 1) (hq : D.q = 0) (hd : D.d 1 = 0)
    (i : S) (hi : 0 < D.d 0 i) :
    D.greedy 2 1 i < D.bypass (D.greedy 1) 1 i := by
  obtain ⟨hl,hr⟩ := D.early_gap hu hq hd i
  rw [hl,hr]
  exact mul_lt_mul_of_pos_left (lt_add_of_pos_right _ hi) D.hb

end RenewableSelfRevision.Supply.Lane

import RenewableSelfRevision.Supply.Bellman

noncomputable section
namespace RenewableSelfRevision.Supply.Lane
open Finset Matrix Sparse Filter Topology
open scoped Classical
variable {S : Type*} [Fintype S] (D : Lane S)

def stroke (F : Value S) (h : ℕ) := D.K *ᵥ F (h-1)
def correction (Y : Value S) (h : ℕ) (i : S) :=
  if h=D.M then D.q * (D.K *ᵥ (Y D.M - Y (D.M-1))) i else 0

theorem distribute (Y : Value S) (h : ℕ) (i : S) :
    (D.K *ᵥ D.fill Y h) i = (1-D.q)*(D.K *ᵥ Y h) i +
      D.q * (D.K *ᵥ Y (min D.M (h+1))) i := by
  have he : D.fill Y h = (1-D.q) • Y h + D.q • Y (min D.M (h+1)) := rfl
  rw [he,mulVec_add,mulVec_smul,mulVec_smul]
  rfl

theorem shift (Y : Value S) {h : ℕ} (hh : 0 < h) (hm : h ≤ D.M) (i : S) :
    D.stroke (D.fill Y) h i = D.fill (D.stroke Y) h i + D.correction Y h i := by
  rw [stroke,distribute,Nat.sub_add_cancel hh,min_eq_right hm,fill,correction]
  rcases hm.eq_or_lt with he|hl
  · subst h
    rw [if_pos rfl,min_eq_left (by omega),stroke,mulVec_sub,Pi.sub_apply]
    ring
  rw [if_neg hl.ne,min_eq_right (by omega),stroke,stroke,Nat.succ_sub_one,add_zero]

theorem next_fill (n h : ℕ) : D.fill (D.greedy (n+1)) h =
    D.b • D.fill (D.fill (D.greedy n)) h + D.u • D.fill (D.gain n) h := by
  ext i
  simp only [fill,rec_greedy,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem fill_gain (n : ℕ) {h : ℕ} (hh : 0 < h) (hm : h ≤ D.M) (i : S) :
    D.fill (D.gain n) h i =
      D.fill (D.stroke (D.fill (D.greedy n))) h i + D.b^n * D.d n i -
        D.b * D.fill (D.fill (D.greedy n)) h i := by
  have hp : 0 < min D.M (h+1) := by omega
  rw [fill,gain_eq _ hh,gain_eq _ hp,fill]
  simp only [fill,stroke]
  ring

theorem wall (n : ℕ) {h : ℕ} (hh : 0 < h) (hm : h ≤ D.M) (i : S) :
    D.gain (n+1) h i =
      (1-D.u)*D.b*D.fill (D.gain n) h i +
      D.u * (D.K *ᵥ D.fill (D.gain n) (h-1)) i -
      D.b^(n+1)*(D.d n i - D.d (n+1) i) +
      D.b*D.correction (D.fill (D.greedy n)) h i := by
  rw [gain_eq _ hh,next_fill,next_fill,mulVec_add,mulVec_smul,mulVec_smul,
    Pi.add_apply,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,Pi.smul_apply,Pi.smul_apply]
  have hs := D.shift (D.fill (D.greedy n)) hh hm i
  rw [stroke] at hs
  rw [hs,fill_gain _ _ hh hm,pow_succ]
  simp only [smul_eq_mul]
  ring

theorem monotone_greedy (n : ℕ)
    (hu : ∀ a b, a ≤ b → b ≤ D.M → D.greedy n a ≤ D.greedy n b)
    (hh : ∀ h ≤ D.M, 0 ≤ D.gain n h) :
    ∀ a b, a ≤ b → b ≤ D.M → D.greedy (n+1) a ≤ D.greedy (n+1) b := by
  intro a b hab hm i
  have h := D.fill_mono hu hab hm i
  rcases (Nat.zero_le a).eq_or_lt with hz|ha
  · rw [rec_greedy,rec_greedy,←hz,gain_zero,Pi.zero_apply,mul_zero,add_zero]
    rw [←hz] at h
    exact (mul_le_mul_of_nonneg_left h D.hb.le).trans (le_add_of_nonneg_right
      (mul_nonneg D.hu.1 (hh b hm i)))
  have hb : 0 < b := ha.trans_le hab
  simp only [greedy,bypass,offerValue,if_neg ha.ne',if_neg hb.ne',draw]
  exact add_le_add (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left h D.hb.le) (sub_nonneg.mpr D.hu.2))
    (mul_le_mul_of_nonneg_left (add_le_add_right
      (monotone_vec D.nn (D.fill_mono hu (Nat.sub_le_sub_right hab 1) (by omega)) i) _) D.hu.1)

end RenewableSelfRevision.Supply.Lane

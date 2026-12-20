import RenewableSelfRevision.Transport.Potential
import RenewableSelfRevision.Perron.Loss

/-! Any missed local cut gives a finite defeating word, independently
of capacity or pre-existing stock. -/
set_option autoImplicit false
noncomputable section
namespace RenewableSelfRevision.Transport.Routes
open Markov Markov.Law Reserve Filter Finset Relation
open scoped Classical
variable {S A V : Type*} [Fintype A] {Q : Law S A} (R : Routes Q V)

theorem realize {i : S} {v : V} {s : ℝ} (h : R.FromSource i v s) :
    ∃ (j : S) (w : List A), Q.admissible j w ∧ Q.last j w = i ∧
      ∀ B x, R.paid B j x w → R.finish B j x w v ≤ s := by
  induction h with
  | birth i a v hp hv =>
    refine ⟨i,[a],⟨hp,trivial⟩,rfl,?_⟩
    intro B x _
    simp [finish,advance,hv]
  | carry i a u v s hp hv h ih =>
    obtain ⟨j,w,hw,he,hs⟩ := ih
    refine ⟨j,w++[a],?_,?_,?_⟩
    · rw [admissible_append,he]
      exact ⟨hw,hp,trivial⟩
    · rw [last_append,he]
      rfl
    · intro B x hx
      rw [paid_append,he] at hx
      have hh := (funded_bounds (hx.2.1 u)).2
      rw [finish_append,he,finish,finish,advance,hv]
      exact (remaining_le hh _).trans (sub_le_sub_right (hs B x hx.1) _)

def defeats (i : S) (w : List A) : Prop := ∀ B x, ¬ R.paid B i x w

theorem defeating_word (h : ¬R.Cut) :
    ∃ i w, Q.admissible i w ∧ R.defeats i w := by
  unfold Cut at h
  push Not at h
  obtain ⟨i,v,s,hs,a,hp,n,hn⟩ := h
  obtain ⟨j,w,hw,he,hh⟩ := R.realize hs
  refine ⟨j,w++[a],?_,?_⟩
  · rw [admissible_append,he]
    exact ⟨hw,hp,trivial⟩
  · intro B x hx
    rw [paid_append,he] at hx
    exact hn.not_ge ((funded_prefix (hx.2.1 v) n).trans (hh B x hx.1))

theorem defeat_from (h : ¬R.Cut) (j : S) :
    ∃ w, 0 < Q.weightPath j w ∧ R.defeats j w := by
  obtain ⟨i,w,hw,hd⟩ := R.defeating_word h
  obtain ⟨v,hv,he⟩ := Perron.reach_word Q j i
  refine ⟨v++w,(Q.weightPath_pos ..).mpr ?_,?_⟩
  · rw [admissible_append,he]
    exact ⟨hv,hw⟩
  · intro B x hx
    rw [paid_append,he] at hx
    exact hd B _ hx.2

theorem defeat_bound {w : List A} {i : S} (h : R.defeats i w)
    (B : ℝ) (x : V → ℝ) {n : ℕ} (hn : w.length ≤ n) :
    Q.probability n i (R.paid B i x) ≤ 1 - Q.weightPath i w := by
  have hi : Q.weightPath i w ≤ Q.probability w.length i (fun v => v = w) := by
    rw [Perron.probability_sum]
    exact single_le_sum (fun v _ => Q.weightPath_nn i v)
      (by simp)
  rw [← Perron.probability_prefix Q hn] at hi
  have hh : Q.probability n i (R.paid B i x) ≤
      Q.probability n i (fun v => ¬ v.take w.length = w) := by
    refine Q.probability_mono fun v _ hv he => ?_
    have heq := (R.paid_append B i x (v.take w.length) (v.drop w.length)).mp
      (by rwa [List.take_append_drop])
    exact h B x (he ▸ heq.1)
  rw [Perron.probability_compl] at hh
  linarith

variable [Fintype S] [Nonempty S]

theorem uniform_failure (h : ¬R.Cut) :
    ∃ (N : ℕ) (b : ℝ), 0 < N ∧ 0 < b ∧
      ∀ B i x, Q.probability N i (R.paid B i x) ≤ 1-b := by
  choose w hw hd using R.defeat_from h
  obtain ⟨k,_,hk⟩ := exists_max_image univ (fun i => (w i).length) univ_nonempty
  obtain ⟨j,_,hj⟩ := exists_min_image univ (fun i => Q.weightPath i (w i)) univ_nonempty
  refine ⟨(w k).length+1,_,Nat.succ_pos _,hw j,?_⟩
  intro B i x
  exact (R.defeat_bound (hd i) B x ((hk i (mem_univ i)).trans (Nat.le_succ _))).trans
    (sub_le_sub_left (hj i (mem_univ i)) _)


theorem failure_exponential (h : ¬R.Cut) :
    ∃ (C r : ℝ), 1 ≤ C ∧ 0 < r ∧
      ∀ B i x n, Q.probability n i (R.paid B i x) ≤ C * Real.exp (-r*n) := by
  obtain ⟨N,b,hN,hb,hu⟩ := R.uniform_failure h
  have hn : 0 < (N:ℝ) := by exact_mod_cast hN
  refine ⟨Real.exp b,b/N,Real.one_le_exp_iff.mpr hb.le,div_pos hb hn,?_⟩
  intro B i x n
  exact Perron.upper_rate Q (R.paid B) (R.finish B) (fun _ _ => True) (R.paid_append B)
    hN (div_pos hb hn).le (div_mul_cancel₀ _ hn.ne').le (fun _ _ _ _ _ => trivial)
    (fun j y _ => (hu B j y).trans (by linarith [Real.add_one_le_exp (-b)]))
    n i x trivial

end RenewableSelfRevision.Transport.Routes
namespace RenewableSelfRevision.Transport
open Perron Perron.Block Markov
variable {S A V : Type*} [Fintype A] [Fintype S] [Nonempty S] (P : Block S A)
    (R : Routes P.eigen.law V)

theorem failed_cut_loss (h : ¬ R.Cut) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ B i x,
      factor (P.mass i (R.paid B i x)) / P.eigen.root ≤ r := by
  obtain ⟨C,c,hC,hc,hu⟩ := R.failure_exponential h
  refine ⟨Real.exp (-c),Real.exp_pos _,Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hc),?_⟩
  intro B i x
  rw [div_le_iff₀ P.eigen.pos]
  apply factor_le (C := P.distortion * C)
    (mul_pos (zero_lt_one.trans_le P.distortion_ge) (zero_lt_one.trans_le hC))
    (mul_pos (Real.exp_pos _) P.eigen.pos).le (P.mass_nn i _)
  intro n
  have he := (P.mass_shadow P.eigen.law (i := i) (z := i) (fun _ => rfl)
    (R.paid B i x) n).2.trans
      (mul_le_mul_of_nonneg_left (hu B i x n) (zero_le_one.trans P.distortion_ge))
  rw [div_le_iff₀ (pow_pos P.eigen.pos n),mul_comm (-c),Real.exp_nat_mul,← mul_assoc,mul_assoc
    (P.distortion * C)] at he
  rwa [mul_pow]

end RenewableSelfRevision.Transport

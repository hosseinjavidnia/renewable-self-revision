import RenewableSelfRevision.Ensemble.Sites

open Real Set Filter Topology
open RenewableSelfRevision.Supply RenewableSelfRevision.Hardware.Bearing
noncomputable section
namespace RenewableSelfRevision.Ensemble.Drive

variable (c : Drive)

def after (χ : ℝ) (i : Bool) :=
  Wear.mass χ c.base (fun n => runs c.base c.u c.v c.q n i)

theorem wear (χ : ℝ) (i : Bool) (n : ℕ) :
    c.after χ i n = χ^n*runs c.base c.u c.v c.q n i +
    (1-χ)*∑ t ∈ Finset.range n, χ^t*runs c.base c.u c.v c.q (t+1) i*c.base^(n-1-t) := by
  rw [after,Wear.mass,Wear.losses]

theorem comparison {χ : ℝ} (hχ : χ ∈ Set.Icc (0:ℝ) 1) :
    ∃ a A, 0 < a ∧ 0 < A ∧ ∀ i n,
      a * Wear.main χ c.base c.rate n ≤ c.after χ i n ∧
        c.after χ i n ≤ A * Wear.main χ c.base c.rate n := by
  obtain ⟨a,A,ha,hA,h⟩ := c.working
  exact ⟨a,A,ha,hA,fun i n => Wear.ordered hχ c.base_pos.le (h i) n⟩

/-- At every age these four data are sufficient. d and w refer to
disjoint prepared subevents. D and W are upper supporting site masses.
The terminal test credits physical turns with a fresh replacement. -/
structure Trial (χ d w D W : ℝ) (m n : ℕ) (P J : ℝ) : Prop where
  honest : d*c.base^n + w*c.after χ true n ≤ P
  ceiling : P ≤ D*c.base^(n-1) + W*c.after χ true n
  turn : ∃ last : Bool, w*χ^n*c.marked.frequent n (true,last) (n/m) ≤ J
  requires : J ≤ W*c.after χ true n

/-- d,w are pre-age probabilities, and depend on material density. -/
theorem order {χ : ℝ} (hχ : χ ∈ Icc (0:ℝ) 1) :
    ∃ a A, 0 < a ∧ 0 < A ∧ ∀ (d w D W : ℝ), 0 ≤ d → 0 ≤ w → 0 ≤ D → 0 ≤ W →
      ∀ {m n : ℕ} {P J}, Trial c χ d w D W m n P J →
      a*(d*c.base^n + w*Wear.main χ c.base c.rate n) ≤ P ∧
      P ≤ A*(D*c.base^n + W*Wear.main χ c.base c.rate n) := by
  obtain ⟨a,A,ha,hA,h⟩ := c.comparison hχ
  have hb := c.base_pos
  have hb' := c.gap.1.trans c.gap.2
  have hp := hb.trans c.gap.1
  refine ⟨min 1 a,max c.base⁻¹ A,lt_min one_pos ha,hA.trans_le (le_max_right ..),?_⟩
  intro d w D W hd hw hD hW m n P J T
  have hm : 0 ≤ Wear.main χ c.base c.rate n := by
    unfold Wear.main
    rw [layers_sum]
    exact add_nonneg (pow_nonneg (mul_nonneg hχ.1 hp.le) _)
      (mul_nonneg (mul_nonneg (sub_nonneg.mpr hχ.2) hp.le)
        (Finset.sum_nonneg fun _ _ => mul_nonneg (pow_nonneg (mul_nonneg hχ.1 hp.le) _)
          (pow_nonneg hb.le _)))
  constructor
  · apply le_trans _ T.honest
    rw [mul_add,mul_left_comm (min 1 a) w]
    exact add_le_add (mul_le_of_le_one_left (by positivity) (min_le_left ..))
      (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right (min_le_right ..) hm).trans
        (h true n).1) hw)
  apply le_trans T.ceiling
  rw [mul_add,mul_left_comm (max _ _) W,mul_left_comm (max _ _) D]
  have he : c.base^(n-1) ≤ c.base⁻¹*c.base^n := by
    rw [le_inv_mul_iff₀ hb,←pow_succ']
    exact pow_le_pow_of_le_one hb.le hb'.le (by omega)
  exact add_le_add (mul_le_mul_of_nonneg_left
    (he.trans (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity))) hD)
    (mul_le_mul_of_nonneg_left ((h true n).2.trans
      (mul_le_mul_of_nonneg_right (le_max_right ..) hm)) hW)

theorem above {χ : ℝ} (hχ : χ ∈ Icc (0:ℝ) 1) (hh : c.base < χ*c.rate)
    {m : ℕ} (hm : c.certificate m) :
    ∃ a A, 0 < a ∧ 0 < A ∧ ∀ᶠ n in atTop, ∀ {d w D W P J}, 0 ≤ w → 0 ≤ W →
      Trial c χ d w D W m n P J →
      a*w*(χ*c.rate)^n ≤ J ∧ J ≤ A*W*(χ*c.rate)^n := by
  obtain ⟨a,_,ha,_,h⟩ := hm
  obtain ⟨_,A,_,hA,h'⟩ := c.comparison hχ
  have hp := c.base_pos.trans c.gap.1
  let R := 1+(1-χ)*c.rate/(χ*c.rate-c.base)
  have he : 0 < R := add_pos_of_pos_of_nonneg one_pos
    (div_nonneg (mul_nonneg (sub_nonneg.mpr hχ.2) hp.le) (sub_pos.mpr hh).le)
  refine ⟨a,A*R,ha,mul_pos hA he,?_⟩
  filter_upwards [h] with n hn
  intro d w D W P J hw hW T
  constructor
  · obtain ⟨i,hi⟩ := T.turn
    have hh := mul_le_mul_of_nonneg_left (hn (true,i)).1
      (mul_nonneg hw (pow_nonneg hχ.1 n))
    rw [mul_pow]
    linarith
  have he' := (Wear.above hχ c.base_pos.le hp.le hh n).2
  have hu := mul_le_mul_of_nonneg_left ((h' true n).2.trans
    (mul_le_mul_of_nonneg_left he' hA.le)) hW
  unfold R
  linarith only [hu,T.requires]

end RenewableSelfRevision.Ensemble.Drive

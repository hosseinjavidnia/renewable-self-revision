import RenewableSelfRevision.Ensemble.Scarce

open Real Set Matrix Finset Filter Topology
open RenewableSelfRevision.Supply RenewableSelfRevision.Sparse RenewableSelfRevision.Ensemble.Profiles
noncomputable section
namespace RenewableSelfRevision.Ensemble.Machine

variable {S : Type*} [Fintype S] [DecidableEq S]
    {b u q l D : ℝ} (T : Machine S b u q l D)

def unrestricted (M h n : ℕ) := served b u q (survival T.K T.ν) M h n

/-- Submass with no missed calls and more than m correctly
replenished changes. No condition on the final stock. -/
def funded (M h n m : ℕ) := avg u q n (fun w => if noMiss M h w then
    T.ν ⬝ᵥ T.calls (fun j => if m < j then 1 else 0) w 0 else 0)

def fullCost (M h n : ℕ) := avg u q n (fun w => if noMiss M h w then
    b^(n-offers w)*survival T.K T.ν (offers w) else 0)

omit [DecidableEq S] in
theorem test_mono {f g : ℕ → ℝ} (h : ∀ i, f i ≤ g i) (w : List Flag) :
    T.ν ⬝ᵥ T.calls f w 0 ≤ T.ν ⬝ᵥ T.calls g w 0 :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (T.calls_mono h w 0 i) (T.init i)

omit [DecidableEq S] in
theorem test_pos {f : ℕ → ℝ} (h : ∀ i, 0 ≤ f i) (w : List Flag) :
    0 ≤ T.ν ⬝ᵥ T.calls f w 0 := by
  simpa only [calls_zero,dotProduct_zero] using T.test_mono (f:=fun _ => 0) h w

theorem call_weight (w : List Flag) :
    T.ν ⬝ᵥ T.calls (fun _ => 1) w 0 = b^(w.length-offers w)*survival T.K T.ν (offers w) := by
  rw [total,dotProduct_smul,smul_eq_mul,survival]

theorem subset (M h n m : ℕ) :
    0 ≤ T.funded M h n m ∧ T.funded M h n m ≤ T.unrestricted M h n ∧
    T.fullCost M h n - T.few m n ≤ T.funded M h n m := by
  have hp := T.hb.trans T.inlet.hv
  have hs := (powered_order T.nn T.init hp).pos hp
  have hb := T.hb
  refine ⟨?_,?_,?_⟩
  · rw [←avg_const u q n 0]
    refine avg_mono T.hu.1.le T.hu.2.le T.hq.1.le T.hq.2.le ?_
    intro w _
    dsimp only
    split
    · exact T.test_pos (fun i => by split <;> simp) _
    exact le_rfl
  · refine avg_mono T.hu.1.le T.hu.2.le T.hq.1.le T.hq.2.le ?_
    intro w hw
    dsimp only
    split
    · rename_i h'
      rw [show uses M h w = offers w from h',←hw,←T.call_weight]
      exact T.test_mono (fun _ => by split <;> simp) _
    exact mul_nonneg (pow_pos hb _).le (hs _).le
  rw [sub_le_iff_le_add,fullCost,funded,few,←avg_add]
  refine avg_mono T.hu.1.le T.hu.2.le T.hq.1.le T.hq.2.le ?_
  intro w hw
  dsimp only
  split
  · rw [←hw,←T.call_weight,←sub_le_iff_le_add,←dotProduct_sub,←T.calls_sub]
    exact T.test_mono (fun i => by split_ifs <;> first | omega | simp) w
  rw [zero_add]
  exact T.test_pos (fun i => by split <;> simp) _

/-- The large-degree comparison restricted to no-miss histories.
It holds without an estimate of the number of such histories. -/
theorem counted {r : ℝ} (hr : b < r) :
    ∃ c : ℝ, 0 < c ∧ ∀ M h n : ℕ,
    c*(1+(n:ℝ))^T.degree*(safe b u q T.root M h n-r^n) ≤ T.fullCost M h n := by
  have hv := T.hb.trans T.inlet.hv
  have hb := T.hb
  have hp := T.hb.trans hr
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt (T.root/b) ((one_lt_div hb).mpr hr)
  have he : powerBounds (survival T.K T.ν) T.root T.degree :=
    powered_order T.nn T.init hv
  have ht := he.pos hv
  obtain ⟨c,_,hc,_,h⟩ := he
  let a := c/(1+(m:ℝ))^T.degree
  have ha : 0 < a := by unfold a;positivity
  refine ⟨a,ha,fun M i n => ?_⟩
  rw [mul_sub,sub_le_iff_le_add,←avg_const u q n (a*(1+(n:ℝ))^T.degree*r^n),
    safe,fullCost,←avg_mul,←avg_add]
  refine avg_mono T.hu.1.le T.hu.2.le T.hq.1.le T.hq.2.le ?_
  intro w hw
  dsimp only
  split
  · let j := offers w
    have hj : j ≤ n := (offers_le w).trans hw.le
    rcases le_or_gt (m*j) n with hh|hh
    · exact (mul_le_mul_of_nonneg_left (few_uses hb hv hr hm.le hj hh)
        (by positivity : 0 ≤ a * (1+(n:ℝ))^T.degree)).trans
        (le_add_of_nonneg_left (mul_pos (pow_pos hb _) (ht _)).le)
    have h' : (n:ℝ) < (m:ℝ)*j := by exact_mod_cast hh
    have hu' : a * (1+(n:ℝ))^T.degree ≤ c * (1+(j:ℝ))^T.degree := by
      unfold a
      rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),mul_assoc,←mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by nlinarith) _) hc.le
    refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hu' (pow_pos hv j).le).trans
      (h j).1) (pow_pos hb _).le
  rw [mul_zero,zero_add];positivity

theorem polynomial (hl : 2/3 < l) :
    ∃ (m : ℕ) (c C A r : ℝ), 0 < m ∧ 0 < c ∧ 0 < C ∧ 0 < A ∧ b < r ∧ r < ideal b u T.root ∧
      ∀ M h n : ℕ, let f := (1+(n:ℝ))^T.degree
        f*(c*safe b u q T.root M h n - A*r^n) ≤ T.funded M h n (n/m) ∧
        T.unrestricted M h n ≤ f*(C*Supply.scalar b u q T.root M h n) := by
  obtain ⟨m,B,s,hm,hB,hs,hs',h⟩ := T.scarce hl
  obtain ⟨r,hr,hr'⟩ := exists_between (max_lt T.inlet.hi hs')
  have hb := lt_of_le_of_lt (le_max_left ..) hr
  have hv := T.hb.trans T.inlet.hv
  obtain ⟨c,hc,he⟩ := T.counted hb
  obtain ⟨_,C,_,hC,hg⟩ := served_comparison T.hb (Ioo_subset_Icc_self T.hu)
    (Ioo_subset_Icc_self T.hq) hv hb (powered_order T.nn T.init hv)
  refine ⟨m,c,C,c+B,r,hm,hc,hC,add_pos hc hB,hb,hr',fun M i n => ?_⟩
  intro f
  constructor
  · have hh := (h n).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hs.le (le_trans (le_max_right ..) hr.le) n) hB.le)
    have ht : 1 ≤ f := one_le_pow₀ (by simp)
    have hu := le_mul_of_one_le_left (mul_nonneg hB.le (pow_pos (T.hb.trans hb) n).le) ht
    apply le_trans _ (T.subset M i n _).2.2
    have hn := he M i n
    change c*f*_ ≤ _ at hn
    linarith only [hn,hh,hu]
  exact (hg M i n).2.trans_eq (by unfold f degree; ring)
end RenewableSelfRevision.Ensemble.Machine

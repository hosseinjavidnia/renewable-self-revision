import RenewableSelfRevision.Perron.Reset

/-! Uniform resets on exponentially long time blocks. -/
set_option autoImplicit false
noncomputable section
namespace RenewableSelfRevision.Perron
open Filter Finset Real Markov Markov.Law Block Reserve
open scoped Topology Classical
variable {S A : Type*} [Fintype A] [Fintype S] [Nonempty S]

def longBlock (β B : ℝ) : ℕ := ⌈exp (β*B)⌉₊

theorem long_pos (β B : ℝ) : 0 < longBlock β B := Nat.ceil_pos.mpr (exp_pos _)

theorem long_limit {β : ℝ} (hb : 0 < β) :
    Tendsto (fun B => (longBlock β B : ℝ)) atTop atTop := by
  apply tendsto_atTop_mono (fun B => Nat.le_ceil (exp (β*B)))
  exact tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hb)

theorem exp_decay {s : ℝ} (hs : 0 < s) (b : ℝ) :
    Tendsto (fun B : ℝ => exp (-s*B+b)) atTop (𝓝 0) := by
  simpa only [neg_mul,exp_add,zero_mul,Function.comp_def] using
    (tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hs)).mul_const (exp b)

theorem long_decay {t β : ℝ} (hb : 0 < β) (ht : β < t) (D K : ℝ) :
    Tendsto (fun B : ℝ => ((longBlock β B:ℝ)+1) * (D * exp (-t*(B-2*K)))) atTop (𝓝 0) := by
  have hh : Tendsto (fun B : ℝ => ((longBlock β B:ℝ)+1) * exp (-t*(B-2*K))) atTop (𝓝 0) := by
    have hu := (exp_decay (sub_pos.mpr ht) (2*t*K)).add ((exp_decay (hb.trans ht) (2*t*K)).const_mul 2)
    rw [mul_zero,add_zero] at hu
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
      (fun B => by dsimp; positivity) ?_
    intro B
    have hceil : (longBlock β B:ℝ)+1 ≤ exp (β*B) + 2 := by
      unfold longBlock
      linarith [Nat.ceil_lt_add_one (exp_pos (β*B)).le]
    apply le_trans (mul_le_mul_of_nonneg_right hceil (exp_pos _).le)
    rw [add_mul,←exp_add]
    dsimp only
    exact le_of_eq (by ring_nf)
  simpa only [mul_zero,mul_left_comm D] using hh.const_mul D

variable (Q : Law S A) (Y : S → A → ℝ) (o : S)

theorem bad_vanish {t K β : ℝ} (hb : 0 < β) (ht : β < t)
    (hz : (shifted Q Y t).eigen.root = 1) (hk : ∀ i a, Y i a ≤ K)
    (hm : Q.mean o (Q.row Y) < 0) (i : S) :
    Tendsto (fun B => Q.probability (longBlock β B) i (bad Q Y K B i)) atTop (𝓝 0) := by
  have hc : Q.center o (Q.row Y) < 0 := by
    rw [Q.mean_weight] at hm
    simpa [center] using hm
  obtain ⟨s,d,C,hs,hd,hC,h⟩ := Q.negative_moment o hc
  let D := (shifted Q Y t).distortion
  have he1 : Tendsto (fun B : ℝ => D * exp (-t*(2*B/3-K))) atTop (𝓝 0) := by
    have hh := (exp_decay (show 0 < 2*t/3 by linarith) (t*K)).const_mul D
    rw [mul_zero] at hh
    exact hh.congr' (Eventually.of_forall fun _ => by dsimp; ring_nf)
  have he2 := long_decay hb ht D K
  have he3 : Tendsto (fun B => C * exp (-d*(longBlock β B : ℝ))) atTop (𝓝 0) := by
    simpa only [add_zero,mul_zero,Function.comp_def] using
      ((exp_decay hd 0).comp (long_limit hb)).const_mul C
  have he4 : Tendsto (fun B : ℝ => C * (1-exp (-d))⁻¹ * exp (-s*(B/3-K))) atTop (𝓝 0) := by
    have hh := (exp_decay (show 0 < s/3 by linarith) (s*K)).const_mul (C * (1-exp (-d))⁻¹)
    rw [mul_zero] at hh
    exact hh.congr' (Eventually.of_forall fun _ => by dsimp; ring_nf)
  have hu := he1.add (he2.add (he3.add he4))
  simp only [add_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (Eventually.of_forall fun _ => probability_nonneg _ _ _ _) ?_
  filter_upwards [eventually_ge_atTop (0:ℝ),eventually_ge_atTop K] with B hB hK
  exact bad_bound Q Y (hb.trans ht) hz hk hB hK hs hd hC h _ _

variable {I : Type*} [Fintype I] (L : I → S → A → List ℝ)

def regenerate (K B : ℝ) (i : S) (v : List A) : Prop :=
  ¬∃ j, bad Q (net (L j)) K B i v

theorem regeneration {K β : ℝ} (hb : 0 < β) (hL : ∀ j, boundedLists (L j) K)
    (hm : ∀ j, Q.mean o (Q.row (net (L j))) < 0)
    (hz : ∀ j, ∃ t, β < t ∧ (shifted Q (net (L j)) t).eigen.root = 1) :
    ∀ᶠ B in atTop, ∀ i, (1:ℝ)/2 ≤
      Q.probability (longBlock β B) i (regenerate Q L K B i) := by
  apply eventually_all.mpr
  intro i
  have h (j : I) : Tendsto (fun B => Q.probability (longBlock β B) i
      (bad Q (net (L j)) K B i)) atTop (𝓝 0) := by
    obtain ⟨t,ht,hr⟩ := hz j
    have hk (x : S) (a : A) : net (L j) x a ≤ K := by
      simpa only [List.take_length,net] using
        (abs_le.mp (hL j x a (L j x a).length)).2
    exact bad_vanish Q (net (L j)) o hb ht hr hk (hm j) i
  have hh := tendsto_finset_sum univ (fun j _ => h j)
  simp only [sum_const_zero] at hh
  filter_upwards [hh.eventually (gt_mem_nhds (show (0:ℝ)<1/2 by norm_num))] with B hB
  let F (j : I) := bad Q (net (L j)) K B i
  have hu := Q.probability_finite univ (longBlock β B) i F
  simp only [mem_univ,true_and] at hu
  have hp := hu.trans hB.le
  unfold regenerate
  rw [probability_compl]
  unfold F at hp
  linarith

end RenewableSelfRevision.Perron

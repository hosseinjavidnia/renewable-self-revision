import RenewableSelfRevision.Predictor.Poisson
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Measure.Real

noncomputable section
namespace RenewableSelfRevision.Response
open Filter Topology Set Real Finset
open scoped Classical
open RenewableSelfRevision.Predictor

def cdf (m : ℕ) (u : ℝ) := ∑ i ∈ Finset.range m, poisson u i

def leftStock (m : ℕ) (u : ℝ) := ∑ i ∈ Finset.range m, ((m:ℝ)-i)*poisson u i

theorem convolution (u v : ℝ) (n : ℕ) :
    (∑ k ∈ Finset.range (n+1), poisson u k * poisson v (n-k)) = poisson (u+v) n := by
  simp only [poisson,add_pow,Finset.sum_div,Finset.mul_sum,neg_add,exp_add]
  refine sum_congr rfl fun k hk => ?_
  have he : (n.choose k:ℝ) * k.factorial * (n-k).factorial = n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (Nat.le_of_lt_succ (mem_range.mp hk))
  field_simp
  rw [← he]
  ring

theorem poisson_succ (n : ℕ) (u : ℝ) :
    poisson u (n+1) * ((n:ℝ)+1) = poisson u n * u := by
  rw [poisson,poisson,pow_succ,Nat.factorial_succ]
  push_cast
  field_simp

theorem derivative_mass (n : ℕ) (u : ℝ) :
    HasDerivAt (fun x => poisson x (n+1)) (poisson u n-poisson u (n+1)) u := by
  have he := ((hasDerivAt_id' u).neg.exp).fun_mul
    (((hasDerivAt_id' u).pow (n+1)).div_const (n+1).factorial)
  convert he using 1
  rw [poisson,poisson,Nat.factorial_succ]
  simp only [Nat.succ_sub_one,Nat.cast_succ,Nat.cast_mul,Pi.neg_apply,Pi.pow_apply]
  field_simp
  ring

theorem cdf_succ (n : ℕ) (u : ℝ) : cdf (n+1) u = cdf n u + poisson u n :=
  Finset.sum_range_succ .. 

theorem cdf_deriv (n : ℕ) (u : ℝ) : HasDerivAt (cdf (n+1)) (-poisson u n) u := by
  induction n with
  | zero =>
    unfold cdf
    simpa [poisson] using (hasDerivAt_id' u).neg.exp
  | succ n ih =>
    have he := ih.add (derivative_mass n u)
    rw [show -poisson u n + (poisson u n - poisson u (n+1)) = -poisson u (n+1) by ring] at he
    exact he.congr_of_eventuallyEq (Eventually.of_forall fun x => cdf_succ (n+1) x)

theorem cdf_continuous (n : ℕ) : Continuous (cdf n) := by
  unfold cdf poisson
  fun_prop

theorem cdf_strict {n : ℕ} (hn : 0 < n) :
    StrictAntiOn (cdf n) (Ici (0:ℝ)) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  refine strictAntiOn_of_deriv_neg (convex_Ici _) (cdf_continuous _).continuousOn ?_
  intro u hu
  rw [interior_Ici] at hu
  have hm : 0 < u := hu
  rw [(cdf_deriv m u).deriv]
  apply neg_lt_zero.mpr
  rw [poisson]
  positivity

theorem cdf_anti (n : ℕ) :
    AntitoneOn (cdf n) (Ici (0:ℝ)) := by
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · intro x _ y _ _
    simp [cdf]
  exact (cdf_strict hn).antitoneOn

theorem cdf_decays (m : ℕ) : Tendsto (cdf m) atTop (𝓝 0) := by
  have hh (i : ℕ) : Tendsto (fun u => poisson u i) atTop (𝓝 0) := by
    simpa [poisson,←mul_div_assoc,mul_comm (exp _),div_mul_eq_mul_div] using
      (tendsto_pow_mul_exp_neg_atTop_nhds_zero i).div_const (i.factorial:ℝ)
  simpa [cdf] using (tendsto_finset_sum (Finset.range m) (fun i _ => hh i))




theorem stock_succ (m : ℕ) (u : ℝ) :
    leftStock (m+1) u = leftStock m u + cdf (m+1) u := by
  rw [leftStock,sum_range_succ,leftStock,cdf,sum_range_succ,Nat.cast_succ]
  rw [←add_assoc,←sum_add_distrib]
  congr 1
  · exact sum_congr rfl fun i _ => by ring
  ring

theorem cdf_zero (n : ℕ) : cdf (n+1) 0 = 1 := by
  induction n with
  | zero => simp [cdf,poisson]
  | succ n ih => rw [cdf_succ,ih]; simp [poisson]

theorem stock_zero (m : ℕ) : leftStock m 0 = m := by
  induction m with
  | zero => simp [leftStock]
  | succ n ih => rw [stock_succ,cdf_zero,ih,Nat.cast_succ]

theorem stock_strict {m : ℕ} (hm : 0 < m) :
    StrictAntiOn (leftStock m) (Ici (0:ℝ)) := by
  induction m with
  | zero => exact (lt_irrefl _ hm).elim
  | succ m ih =>
    intro x hx y hy h
    rw [stock_succ,stock_succ]
    refine add_lt_add_of_le_of_lt ?_ (cdf_strict (Nat.succ_pos m) hx hy h)
    rcases Nat.eq_zero_or_pos m with rfl|hn
    · simp [leftStock]
    exact (ih hn hx hy h).le

theorem stock_continuous (m : ℕ) : Continuous (leftStock m) := by
  unfold leftStock poisson
  fun_prop

theorem stock_decays (m : ℕ) : Tendsto (leftStock m) atTop (𝓝 0) := by
  induction m with
  | zero => simp [show leftStock 0 = (fun _ => 0) from by ext; simp [leftStock]]
  | succ n ih =>
    rw [show leftStock (n+1) = leftStock n + cdf (n+1) by ext; exact stock_succ _ _]
    exact (ih.add (cdf_decays _)).trans_eq (by simp)

theorem valence {m : ℕ} (hm : 0 < m) {u : ℝ} (hu : 0 < u) :
    leftStock m u - m < 0 :=
  sub_neg.mpr ((stock_strict hm (left_mem_Ici) hu.le hu).trans_eq (stock_zero _))

def danger (m : ℕ) (H b : ℝ) := {k : ℝ | 0 < k ∧ leftStock m (k*H) < b}

theorem finite_danger (m : ℕ) {H b : ℝ} (ht : 0 < H) (hb : 0 < b) :
    IsOpen (danger m H b) ∧ (danger m H b).Nonempty := by
  have hh := (stock_decays m).comp (tendsto_id.atTop_mul_const ht)
  exact ⟨isOpen_Ioi.inter (isOpen_lt ((stock_continuous m).comp
    (continuous_id.mul continuous_const)) continuous_const),
    ((eventually_gt_atTop 0).and (hh.eventually (gt_mem_nhds hb))).exists⟩

theorem danger_pair {m : ℕ} (hm : 0 < m) {H b : ℝ} (ht : 0 < H) (hb : b ∈ Ioo (0:ℝ) m) :
    ∃ k K : ℝ, 0 < k ∧ k < K ∧ leftStock m (K*H) < b ∧ b < leftStock m (k*H) := by
  have hc : Continuous (fun k : ℝ => leftStock m (k*H)) :=
    (stock_continuous m).comp (continuous_id.mul continuous_const)
  obtain ⟨k,hk,h⟩ := ((show ∀ᶠ k in 𝓝[>] (0:ℝ), 0 < k from self_mem_nhdsWithin).and
    ((hc.continuousWithinAt (x:=0)).eventually (lt_mem_nhds
      (show b < leftStock m (0*H) by rw [zero_mul,stock_zero];exact hb.2)))).exists
  obtain ⟨K,hK,he⟩ := (finite_danger m ht hb.1).2
  have hp : 0 < k := hk
  refine ⟨k,K,hp,?_,he,h⟩
  by_contra! h'
  exact (lt_trans he h).not_ge ((stock_strict hm).antitoneOn
    (mul_pos hK ht).le (mul_pos hp ht).le (mul_le_mul_of_nonneg_right h' ht.le))




theorem impact_mean (m : ℕ) (u : ℝ) :
    HasSum (fun n : ℕ => max 0 ((m:ℝ)-n) * poisson u n) (leftStock m u) := by
  have hh (n : ℕ) (h : n ∉ Finset.range m) : max 0 ((m:ℝ)-n) * poisson u n = 0 := by
    have hu := Nat.le_of_not_gt (mt mem_range.mpr h)
    rw [max_eq_left (sub_nonpos.mpr (by exact_mod_cast hu)),zero_mul]
  have hs : leftStock m u = ∑ n ∈ Finset.range m, max 0 ((m:ℝ)-n) * poisson u n := by
    refine sum_congr rfl fun n hn => ?_
    have hl := (mem_range.mp hn).le
    rw [max_eq_right (sub_nonneg.mpr (by exact_mod_cast hl))]
  rw [hs]
  exact hasSum_sum_of_ne_finset_zero hh

theorem shield_advantage {m : ℕ} (hm : 0 < m) {k K t H : ℝ}
    (hk : 0 ≤ k) (hK : k < K) (ht : 0 ≤ t) (hH : t < H) :
    cdf m (K*H) < cdf m (K*t+k*(H-t)) := by
  have hp := hk.trans_lt hK
  exact cdf_strict hm (add_nonneg (mul_nonneg hp.le ht) (mul_nonneg hk (sub_nonneg.mpr hH.le)))
    (mul_nonneg hp.le (ht.trans hH.le)) (by linarith [mul_pos (sub_pos.mpr hK) (sub_pos.mpr hH)])

theorem shield_gate {m : ℕ} (hm : 0 < m) {k K t H u U L : ℝ}
    (hk : 0 ≤ k) (hK : 0 ≤ K) (ht : 0 ≤ t) (hH : t ≤ H)
    (hu : k ≤ u) (hv : K ∈ Icc L U) (hs : U*t+u*(H-t) < L*H) :
    cdf m (K*H) < cdf m (K*t+k*(H-t)) :=
  cdf_strict hm (add_nonneg (mul_nonneg hK ht) (mul_nonneg hk (sub_nonneg.mpr hH)))
    (mul_nonneg hK (ht.trans hH))
    ((add_le_add (mul_le_mul_of_nonneg_right hv.2 ht)
      (mul_le_mul_of_nonneg_right hu (sub_nonneg.mpr hH))).trans_lt
      (hs.trans_le (mul_le_mul_of_nonneg_right hv.1 (ht.trans hH))))

end RenewableSelfRevision.Response


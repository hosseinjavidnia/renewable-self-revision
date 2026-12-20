import RenewableSelfRevision.Missed.Visit
import RenewableSelfRevision.Soft.Mixture

/-! Applying the block loss at price −1 per invocation gives exponential
exclusion of continuous operation with too few distinguishing reports. -/
noncomputable section
namespace RenewableSelfRevision.Missed
open Filter Finset Topology Markov Markov.Law Real Soft
open scoped Classical
variable {S A X : Type*} [Fintype A] (Q : Law S A) (R : Rule S A X)
  {p q β C c r u : ℝ} {n N : ℕ} {i : S} {x : X}

variable [Fintype S] (j : S) (e : A)

theorem frequency (hp : 0 ≤ p) (hp' : p < 1) (he : 0 < Q.p j e)
    (b : ℝ) (h : S → ℝ) :
    ∃ c D : ℝ, 0 < c ∧ 0 < D ∧
      ∀ (U : Offered S A X ℝ), counts Q j e U →
        ∀ (n : ℕ) i x v, physical Q U b h 0 p (fun m => m ≤ c*n) n i x 0 v →
          v ≤ D * exp ((b-c)*n) := by
  obtain ⟨M,hM⟩ := uniform_visit Q (show (1:ℝ)/2 < 1 by norm_num)
  let N := M+1
  let q := max p (exp (-1))
  have hq : 0 ≤ q := hp.trans (le_max_left _ _)
  have hq' : q < 1 := max_lt hp' (exp_lt_one_iff.mpr (by norm_num))
  let a := Q.p j e/2
  have ha : 0 < a := half_pos he
  let r := (1-q)*a
  have hr : 0 < r := mul_pos (sub_pos.mpr hq') ha
  have hN : 0 < N := Nat.succ_pos _
  let c := r/N/2
  have hc : 0 < c := by unfold c; positivity
  obtain ⟨H,_,hH⟩ := finite_bound h
  refine ⟨c,exp (r+2*H),hc,exp_pos _,?_⟩
  intro U hu n i x v hv
  let g := -(ContinuousLinearMap.id ℝ ℝ)
  let d := H+c*n
  have hh (k : S) (z : ℝ) (hz : z ≤ c*n) : 0 ≤ h k + d + (0 : ℝ →L[ℝ] ℝ) z + 1*g z := by
    simp only [d,g,ContinuousLinearMap.zero_apply,ContinuousLinearMap.neg_apply,
      ContinuousLinearMap.id_apply,one_mul]
    linarith [(abs_le.mp (hH k)).1]
  have hw := reprice Q U b h 0 p _ g 1 _ hh hv
  have hF (i : S) (_ : X) : Q.probability N i (avoids Q j e i) ≤ 1 - a := by
    refine (avoids_le Q j e M i).trans ?_
    unfold a
    nlinarith [mul_le_mul_of_nonneg_left (hM i j) he.le]
  have hT := from_block (frequency_test Q j e hu hp hp') hq hq'.le hN ha.le hF n
  have h' := (div_le_iff₀ (exp_pos _)).mp (hT i x _ hw)
  refine h'.trans ?_
  rw [← exp_add,← exp_add,← exp_add,exp_le_exp]
  simp only [map_zero,mul_zero,add_zero]
  change r + -(r/N)*n + (↑n*b+h i+d) ≤ _
  unfold d c
  linarith [(abs_le.mp (hH i)).2]

omit [Fintype S] in
theorem conditional_rare {D d a b : ℝ} (hd : 0 < d) {weak total : ℕ → ℝ}
    (hu : ∀ n : ℕ, 0 ≤ weak n ∧ weak n ≤ D * exp ((b-a)*n))
    (hl : ∀ᶠ n : ℕ in atTop, d * exp ((b-a/2)*n) ≤ total n) (ha : 0 < a) :
    Tendsto (fun n => weak n / total n) atTop (𝓝 0) := by
  have h := (tendsto_exp_atBot.comp (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg
    (by linarith : -a/2 < 0))).const_mul (D/d)
  rw [mul_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
  · filter_upwards [hl] with n hn
    exact div_nonneg (hu n).1 ((mul_pos hd (exp_pos _)).le.trans hn)
  filter_upwards [hl] with n hn
  refine (div_le_div_of_nonneg_left (hu n).1 (by positivity) hn).trans ?_
  refine (div_le_div_of_nonneg_right (hu n).2 (by positivity)).trans_eq ?_
  dsimp only [Function.comp_def]
  rw [mul_div_mul_comm,← exp_sub]
  congr 2
  ring

end RenewableSelfRevision.Missed

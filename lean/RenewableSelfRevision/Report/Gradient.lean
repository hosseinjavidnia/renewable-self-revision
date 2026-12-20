import RenewableSelfRevision.Learning.Weighted
import RenewableSelfRevision.JointLearning.Projection

noncomputable section
namespace RenewableSelfRevision.Report
open Filter Topology Set Real Finset
open scoped Classical
open Learning

theorem normalization {x y a b r : ℝ} (hb : |b| ≤ y) (ha : |a-b| ≤ r)
    (hx : |x-y| ≤ r) (hy : 0.004 ≤ y) (hr : r < 0.004) :
    |a/x-b/y| ≤ 2*r/(0.004-r) :=
  conditional_error hb ha hx (by linarith [(abs_le.mp hx).1]) (by linarith) (by linarith)

theorem shortfall_error {u x y E : ℝ} (h : |x-y| ≤ E) :
    |max 0 (u-x+E)-max 0 (u-y)| ≤ 2*E := by
  rw [abs_le]
  have hh := abs_le.mp h
  rcases le_total (u-x+E) 0 with he|he <;> rcases le_total (u-y) 0 with hf|hf
    <;> simp only [max_eq_left he,max_eq_left hf,max_eq_right he,max_eq_right hf]
    <;> constructor <;> linarith

theorem rounded (J w K v : Fin 4 → ℝ)
    (hw : ∀ i, |w i| ≤ 1) (hJ : ∀ i, |J i| ≤ 301)
    (hr : ∀ i, |w i-v i| ≤ 1/10^90) (hs : ∀ i, |J i-K i| ≤ 1/10^90) :
    |gradient v K - gradient w J| ≤ 1/10^86 := by
  rw [Learning.gradient,Learning.gradient,neg_sub_neg,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hi (i : Fin 4) : |w i * J i-v i*K i| ≤ 303/10^90 := by
    have hu : |v i| ≤ 2 := by
      linarith [abs_sub_le (v i) (w i) 0,abs_sub_comm (w i) (v i),hr i,hw i,
        show |w i-0| = |w i| by simp,show |v i-0|=|v i| by simp]
    rw [show w i*J i-v i*K i=(w i-v i)*J i+v i*(J i-K i) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    exact (add_le_add (mul_le_mul (hr i) (hJ i) (abs_nonneg _) (by norm_num))
      (mul_le_mul hu (hs i) (abs_nonneg _) (by norm_num))).trans (by norm_num)
  exact (sum_le_sum (s:=univ) (fun i _ => hi i)).trans (by norm_num)

theorem measurement (a b J K L w W : Fin 4 → ℝ) {u v E A : ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hA : 1/10^6 ≤ ∑ i,a i) (hB : 0 < ∑ i,b i)
    (hu : 0 ≤ u) (hu' : u ≤ 1) (h : |u-v| ≤ 2*E)
    (hδ : ∀ i, |a i-b i| ≤ 2*E) (hD : 0 ≤ A) (hD' : A ≤ 1)
    (hK : ∀ i, |K i-J i| ≤ A) (hJ : ∀ i, |J i| ≤ 300)
    (hw : w = weights u a)
    (hr : ∀ i, |w i-W i| ≤ 1/10^90)
    (hs : ∀ i, |K i-L i| ≤ 1/10^90) :
    |gradient W L - gradient (weights v b) J| ≤
      A+300*(2*E+16*E/(1/10^6))+1/10^86 := by
  have he : 0 ≤ E := by linarith [abs_nonneg (u-v)]
  have hp : 0 < ∑ i,a i := lt_of_lt_of_le (by norm_num) hA
  have hh : ∑ i, |a i-b i| ≤ 8*E :=
    (sum_le_sum (s:=univ) (fun i _ => hδ i)).trans (by simp;linarith)
  have hc := recomputed_gradient ha hb hp hB hu hu' h hh hD (by norm_num) hK hJ
  have hm : ∀ i, |w i| ≤ 1 := by
    subst w
    intro i
    rw [weights,abs_of_nonneg (div_nonneg (mul_nonneg hu (ha _)) hp.le),div_le_one hp]
    exact (mul_le_of_le_one_left (ha i) hu').trans (single_le_sum (fun j _ => ha j) (mem_univ i))
  have hn : ∀ i, |K i| ≤ 301 := by
    intro i
    have e := abs_sub_le (K i) (J i) 0
    simp only [sub_zero] at e
    linarith [hK i,hJ i]
  have hq := rounded K w L W hm hn hr hs
  rw [hw] at hq
  have hf := div_le_div_of_nonneg_left (show 0 ≤ 16*E by positivity)
    (show (0:ℝ)<1/10^6 by norm_num) hA
  rw [show 2*(8*E)=16*E by ring] at hc
  exact (abs_sub_le _ (gradient (weights u a) K) _).trans (by linarith only [hf,hc,hq])


theorem gate {x y a b r e : ℝ} (ha : |x-a| ≤ e) (hb : |y-b| ≤ e)
    (hx : 101*e < |a|) (hy : 101*e < |b|) (hr : 0 ≤ r)
    (ht : |a| + e < r*(|b|-e)) :
    100*e < |x| ∧ 100*e < |y| ∧ |x/y| < r ∧ 0 < x*a ∧ 0 < y*b := by
  have he : 0 ≤ e := (abs_nonneg _).trans ha
  have hh : ∀ v w : ℝ, |v-w| ≤ e → 101*e < |w| → 100*e < |v| ∧ 0 < v*w := by
    intro v w h h'
    have h₁ := abs_sub_le w v 0
    rw [sub_zero,sub_zero,abs_sub_comm] at h₁
    refine ⟨by linarith,?_⟩
    rw [abs_le] at h
    rcases lt_abs.mp h' with hu|hu
    · exact mul_pos (by linarith) (by linarith)
    exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
  have he₁ := hh x a ha hx
  have he₂ := hh y b hb hy
  refine ⟨he₁.1,he₂.1,?_,he₁.2,he₂.2⟩
  have h₁ := abs_sub_le x a 0
  have h₂ := abs_sub_le b y 0
  simp only [sub_zero] at h₁ h₂
  rw [abs_sub_comm b y] at h₂
  rw [abs_div,div_lt_iff₀ (by linarith [he₂.1])]
  exact lt_of_le_of_lt (by linarith : |x| ≤ |a|+e)
    (ht.trans_le (mul_le_mul_of_nonneg_left (by linarith) hr))

theorem protection {x y : ℝ} (hr : |x/y| < 0.0321) :
    0.9989 < 1/(1+(x/y)^2) := by
  rw [lt_div_iff₀ (by positivity)]
  have he := pow_le_pow_left₀ (abs_nonneg _) hr.le 2
  rw [sq_abs] at he
  linarith

set_option exponentiation.threshold 500 in
theorem positive_importance {s g m : ℝ} (hs : 339/10^38 ≤ s)
    (hg : 3/10^11 ≤ |g|) (hm : 0 < m) (hm' : m ≤ 300) :
    1 < 2^384 * (s*(2*g/m))^2 / 8 := by
  have hp : 0 ≤ s := by linarith
  have h₁ : 2*(3/10^11)/300 ≤ |2*g/m| := by
    rw [abs_div,abs_of_pos hm,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact div_le_div₀ (by positivity) (by linarith) hm hm'
  have h₂ := mul_le_mul hs h₁ (by norm_num) hp
  rw [← abs_of_nonneg hp,← abs_mul] at h₂
  have h₃ := pow_le_pow_left₀ (by norm_num) h₂ 2
  rw [sq_abs] at h₃
  exact lt_of_lt_of_le (by norm_num) (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left h₃ (show (0:ℝ) ≤ 2^384 by positivity)) (show (0:ℝ) ≤ 8 by norm_num))



set_option exponentiation.threshold 500 in
theorem implementation_importance {s g m : ℝ} (hs : 339/10^38 ≤ s)
    (hg : 3/10^11 ≤ |g|) (hg' : |g| ≤ 300) (hm : |m| ≤ 300) :
    8 ≤ 2^384 * min 1 (s^2*g^2/(1+g^2+m^2)) := by
  have hh : (3/10^11 : ℝ)^2 ≤ g^2 := by
    simpa [sq_abs] using pow_le_pow_left₀ (by norm_num) hg 2
  have hl : (339/10^38 : ℝ)^2 ≤ s^2 := pow_le_pow_left₀ (by norm_num) hs 2
  have hi (x : ℝ) (hx : |x| ≤ 300) : x^2 ≤ 300^2 := by
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hx 2
  have ht : 1+g^2+m^2 ≤ 180001 := by linarith [hi g hg',hi m hm]
  rw [← div_le_iff₀' (by positivity : 0 < (2:ℝ)^384),le_min_iff]
  refine ⟨by norm_num,?_⟩
  exact le_trans (by norm_num) (div_le_div₀ (by positivity)
    (mul_le_mul hl hh (by positivity) (sq_nonneg _)) (by positivity) ht)

end RenewableSelfRevision.Report

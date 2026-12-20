import RenewableSelfRevision.Predictor.ShieldPolicy

noncomputable section
namespace RenewableSelfRevision.Predictor
open Filter Topology Set Real Finset
open scoped Classical
open RenewableSelfRevision.Learning MeasureTheory

/-- Condition on the first additional mode jump. All later dynamics stay in R. -/
def switched (a T V : ℝ) (R : ℝ → ℝ) :=
  exp (-(a*T))*V + ∫ s in (0:ℝ)..T, a*exp (-(a*s))*R s

structure Residual (a T : ℝ) (R : ℝ → ℝ) : Prop where
  range : ∀ s ∈ Icc 0 T, R s ∈ Icc (0:ℝ) 1
  integrable : IntervalIntegrable (fun s => a*exp (-(a*s))*R s) volume 0 T

variable {a b T V p : ℝ} {R : ℝ → ℝ}

theorem first_jump (ha : 0 < a) (ht : 0 ≤ T) (hr : Residual a T R) (hv : V ∈ Icc (0:ℝ) 1) :
    |switched a T V R - V| ≤ 1 - exp (-(a*T)) := by
  have hn : 0 ≤ ∫ s in (0:ℝ)..T, a*exp (-(a*s))*R s :=
    intervalIntegral.integral_nonneg ht (fun s hs =>
      mul_nonneg (by positivity) (hr.range s hs).1)
  have he : (∫ s in (0:ℝ)..T, a*exp (-(a*s))*R s) ≤ repair a 0 T := by
    refine intervalIntegral.integral_mono_on ht hr.integrable
      ((show Continuous (fun s => a*exp (-((a+0)*s))) by fun_prop).intervalIntegrable ..) ?_
    intro s hs
    rw [add_zero]
    exact mul_le_of_le_one_right (by positivity) (hr.range s hs).2
  rw [repair_eq a 0 T (by positivity),add_zero,div_self ha.ne',one_mul] at he
  have hh : exp (-(a*T)) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  rw [switched,abs_le]
  exact ⟨by linarith [mul_le_of_le_one_right (sub_nonneg.mpr hh) hv.2],
    by linarith [mul_le_of_le_one_left hv.1 hh]⟩

theorem jump_positive (ha : 0 < a) (hb : 0 < b) (ht : 0 < T) :
    0 < repair a 0 (T/2) * repair b 0 (T/2) :=
  mul_pos (repair_range ha le_rfl (by positivity)).1
    (repair_range hb le_rfl (by positivity)).1

theorem two_jumps (ha : 0 < a) (hb : 0 < b) (ht : 0 < T) :
    0 < ∫ s in (0:ℝ)..T, a*exp (-(a*s))*(1-exp (-(b*(T-s)))) := by
  let f := fun s : ℝ => a*exp (-(a*s))*(1-exp (-(b*(T-s))))
  have hc : Continuous f := by unfold f;fun_prop
  refine intervalIntegral.intervalIntegral_pos_of_pos_on (hc.intervalIntegrable ..) ?_ ht
  intro s hs
  exact mul_pos (by positivity) (sub_pos.mpr (exp_lt_one_iff.mpr
    (neg_lt_zero.mpr (mul_pos hb (sub_pos.mpr hs.2)))))

theorem mix_stability {l h l' h' d : ℝ} (hp : p ∈ Icc (0:ℝ) 1)
    (hl : |l'-l| ≤ d) (hh : |h'-h| ≤ d) :
    |mix p l' h' - mix p l h| ≤ d := by
  have h0 := sub_nonneg.mpr hp.2
  rw [abs_le] at hl hh
  rw [mix,mix,abs_le]
  exact ⟨by linarith [mul_le_mul_of_nonneg_left hl.1 h0,mul_le_mul_of_nonneg_left hh.1 hp.1],
    by linarith [mul_le_mul_of_nonneg_left hl.2 h0,mul_le_mul_of_nonneg_left hh.2 hp.1]⟩

structure Tree (a b T : ℝ) where
  l : ℝ
  h : ℝ
  low : ℝ → ℝ
  high : ℝ → ℝ
  hl : l ∈ Icc (0:ℝ) 1
  hh : h ∈ Icc (0:ℝ) 1
  hL : Residual a T low
  hH : Residual b T high

def Tree.static (D : Tree a b T) (p : ℝ) := mix p D.l D.h

def Tree.dynamic (D : Tree a b T) (p : ℝ) :=
  mix p (switched a T D.l D.low) (switched b T D.h D.high)

theorem Tree.distance (D : Tree a b T) (ha : 0 < a) (hb : 0 < b) (ht : 0 ≤ T)
    (hp : p ∈ Icc (0:ℝ) 1) :
    |D.dynamic p-D.static p| ≤ max a b*T := by
  apply mix_stability hp
  · exact (first_jump ha ht D.hL D.hl).trans ((by
      linarith [add_one_le_exp (-(a*T))] : 1-exp (-(a*T)) ≤ a*T).trans
      (mul_le_mul_of_nonneg_right (le_max_left ..) ht))
  exact (first_jump hb ht D.hH D.hh).trans ((by
    linarith [add_one_le_exp (-(b*T))] : 1-exp (-(b*T)) ≤ b*T).trans
    (mul_le_mul_of_nonneg_right (le_max_right ..) ht))

theorem open_win (X Y : Tree a b T) (ha : 0 < a) (hb : 0 < b) (ht : 0 < T)
    (hp : p ∈ Icc (0:ℝ) 1) {f v : ℝ} (hx : f ≤ X.static p) (hy : Y.static p ≤ v)
    (hc : max a b < (f-v)/(2*T)) : Y.dynamic p < X.dynamic p := by
  rw [lt_div_iff₀ (by positivity)] at hc
  linarith [(abs_le.mp (X.distance ha hb ht.le hp)).1,
    (abs_le.mp (Y.distance ha hb ht.le hp)).2]


theorem switch_neighbourhood {X Y : ℝ} (h : Y < X) (ht : 0 < T) :
    let U := {z : ℝ × ℝ | 0 < z.1 ∧ 0 < z.2 ∧ max z.1 z.2 < (X-Y)/(2*T)}
    IsOpen U ∧ U.Nonempty := by
  let d := (X-Y)/(2*T)
  have hd : 0 < d := div_pos (sub_pos.mpr h) (by positivity)
  refine ⟨(isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_const continuous_snd).inter
      (isOpen_lt (continuous_fst.max continuous_snd) continuous_const)),?_⟩
  exact ⟨(d/2,d/2),by dsimp;linarith,by dsimp;linarith,max_lt (by change d/2 < d;linarith)
    (by change d/2 < d;linarith)⟩

theorem Plan.switch_advantage {M : ℕ} {r : ℝ} (P : Plan)
    (hm : 0 < M) (hr : 0 < r) (hp : p ∈ Ioo (0:ℝ) 1)
    (ha : 0 < a) (hb : 0 < b) (hc : max a b < (P.paid M r p - passive p)/(2*2))
    {L H : ℝ → ℝ} (hl : Residual a 2 L) (hh : Residual b 2 H)
    (Y : Tree a b 2) (hy : Y.static p ≤ passive p) :
    Y.dynamic p < mix p (switched a 2 (P.throughput M r*P.tree lowRate) L)
      (switched b 2 (P.throughput M r*P.tree highRate) H) ∧
    0 < ∫ s in (0:ℝ)..2, a*exp (-(a*s))*(1-exp (-(b*(2-s)))) := by
  have ht := repair_range hr le_rfl (P.slice_length hm).1
  have hs (k : ℝ) (hk : 0 < k) : P.throughput M r*P.tree k ∈ Icc (0:ℝ) 1 :=
    ⟨mul_nonneg (pow_nonneg ht.1.le _) (P.tree_range hk).1,
      mul_le_one₀ (pow_le_one₀ ht.1.le ht.2.le) (P.tree_range hk).1 (P.tree_range hk).2⟩
  let X : Tree a b 2 := ⟨_,_,L,H,hs lowRate (by norm_num [lowRate]),
    hs highRate (by norm_num [highRate]),hl,hh⟩
  have he : P.paid M r p = X.static p := by
    simp only [Plan.paid,Plan.policy,Tree.static,X,mix]
    ring
  exact ⟨open_win X Y ha hb (by norm_num) (Ioo_subset_Icc_self hp) he.le hy hc,
    two_jumps ha hb (by norm_num)⟩

end RenewableSelfRevision.Predictor


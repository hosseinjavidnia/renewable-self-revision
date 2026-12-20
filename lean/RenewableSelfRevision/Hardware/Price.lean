import RenewableSelfRevision.Hardware.Trial
import RenewableSelfRevision.Hardware.Capital

open Real Set MeasureTheory ProbabilityTheory Filter Topology RenewableSelfRevision.Formation RenewableSelfRevision.Renewal
open scoped ENNReal
noncomputable section
namespace RenewableSelfRevision.Hardware.Trial

def ceiling : Plant → ℝ
  | .catalyst => 0.706
  | .exchange => 0.86

def optimistic : Plant → ℝ
  | .catalyst => race 50 * race 5
  | .exchange => 1

def interference : Plant → ℝ
  | .catalyst => 0.001
  | .exchange => 0

theorem limits (i : Plant) : 0 < ceiling i ∧ ceiling i < i.lower ∧
    ceiling i + 2*0.004 < i.lower ∧ 0 < optimistic i ∧
    0.86 * optimistic i + interference i ≤ ceiling i := by
  obtain ⟨hl,hu,_⟩ := paired
  cases i <;> norm_num [Plant.lower,ceiling,optimistic,interference]
  constructor <;> linarith

theorem port_upper {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (i : Plant) (Y P E A : Set Ω)
    (h : Y ⊆ (P ∩ A) ∪ E)
    (he : μ.real E ≤ interference i)
    (hp : μ.real P < 0.86)
    (ha : μ.real (P ∩ A) ≤ μ.real P * optimistic i) :
    μ.real Y < ceiling i := by
  obtain ⟨_,_,_,ho,hu⟩ := limits i
  exact ((measureReal_mono h).trans (measureReal_union_le _ _)).trans_lt
    ((add_lt_add_of_lt_of_le (ha.trans_lt (mul_lt_mul_of_pos_right hp ho)) he).trans_le hu)

theorem crossover (i : Plant) {A p M P : ℝ} (hp : 0 < p) (hc : M < P) (t : ℕ) :
    max (A/(P-M)) (log (1/p)/log (i.lower/ceiling i)) < (t:ℝ) ↔
      A+t*M < t*P ∧ ceiling i ^ t < p*i.lower^t := by
  obtain ⟨hu,hl,_⟩ := limits i
  have hh := hu.trans hl
  have hg := log_pos ((one_lt_div hu).mpr hl)
  rw [max_lt_iff,div_lt_iff₀ (sub_pos.mpr hc),div_lt_iff₀ hg,←log_pow,
    log_lt_log_iff (by positivity) (by positivity), div_pow,div_lt_div_iff₀ hp (by positivity)]
  constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith

theorem full (i : Plant) {S : Type} [MeasurableSpace S] (E : Set S) (hE : MeasurableSet E)
    (ν μ : Measure S) (K J : Bool → Kernel S S) {A p M P : ℝ}
    (hp : 0 < p) (hc : M < P)
    (ha : ENNReal.ofReal p ≤ ν E) (hb : μ univ ≤ 1)
    (hm : ∀ b, ∀ x ∈ E, ENNReal.ofReal i.lower ≤ K b x E)
    (hj : ∀ b x, J b x univ ≤ ENNReal.ofReal (ceiling i))
    (signs : List Bool)
    (ht : max (A/(P-M)) (log (1/p)/log (i.lower/ceiling i)) < (signs.length:ℝ)) :
    A+signs.length*M < signs.length*P ∧
    advance (signs.map J) μ univ < advance (signs.map K) ν E := by
  obtain ⟨hw,hl⟩ := (crossover i hp hc _).mp ht
  have hu := advance_upper (signs.map J) μ (d:=ENNReal.ofReal (ceiling i)) (by
    intro W h x; obtain ⟨b,_,rfl⟩ := List.mem_map.mp h; exact hj b x)
  rw [List.length_map] at hu
  have hh := hu.trans (mul_le_of_le_one_right' hb)
  have he := (mul_le_mul' ha le_rfl).trans (i.prescribed E hE K ν signs hm)
  rw [←ENNReal.ofReal_pow (limits i).1.le] at hh
  rw [←ENNReal.ofReal_pow (Plant.bounds i).1.le,←ENNReal.ofReal_mul hp.le] at he
  exact ⟨hw,hh.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by
    have := (Plant.bounds i).1;positivity)).mpr hl |>.trans_le he)⟩

/-- A mandatory model-write exposure can instead lose the first comparison. -/
theorem reverse {u r : ℝ} (hu : 0 < u) (hr : 0 < r) :
    ∃ t : ℝ, 0 < t ∧ exp (-(r*t)) < u := by
  obtain ⟨t,ht,he⟩ := ((eventually_gt_atTop (0:ℝ)).and
    ((tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop hr)).eventually (gt_mem_nhds hu))).exists
  exact ⟨t,ht,he⟩

end RenewableSelfRevision.Hardware.Trial


namespace RenewableSelfRevision.Hardware.Trial

theorem packet (d : ℕ) {C : ℝ} (hc : 0 < C) :
    ∀ᶠ n : ℕ in atTop, let K := n^2
      let W := Lane.cap K
      Nat.sqrt K = n ∧ C*(1+log W)^d < n ∧
      (n:ℝ) < (K:ℝ)/2 := by
  let a := 3+log 1998
  have ha := log_nonneg (show (1:ℝ) ≤ 1998 by norm_num)
  have he := ((Lane.polylog d (C*a^d)).comp tendsto_natCast_atTop_atTop).eventually
    (gt_mem_nhds zero_lt_one)
  filter_upwards [he,eventually_gt_atTop 2] with n hn h
  intro K W
  have hn' : 2 < (n:ℝ) := by exact_mod_cast h
  have hp : (0:ℝ) < n := by linarith
  have hw : (W:ℝ) = 1000*(n:ℝ)^2+998 := by unfold W K Lane.cap;push_cast;ring
  have hu : (W:ℝ) ≤ 1998*(n:ℝ)^2 := by nlinarith
  have hl := Real.log_le_log (by rw [hw];positivity) hu
  rw [log_mul (by norm_num) (by positivity),log_pow] at hl
  have ht : 1+log W ≤ a*(1+log n) := by
    unfold a
    have hh := log_nonneg (show (1:ℝ) ≤ n by linarith)
    push_cast at hl
    linarith [mul_nonneg ha hh]
  refine ⟨by unfold K;rw [sq,Nat.sqrt_eq],?_,by unfold K;push_cast;nlinarith⟩
  have hv := log_nonneg (show (1:ℝ) ≤ W by nlinarith)
  have hl' := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) ht d) hc.le
  rw [mul_pow,←mul_assoc] at hl'
  exact hl'.trans_lt ((div_lt_one hp).mp hn)

theorem sublinear : Tendsto (fun n : ℕ => (n:ℝ)/((n^2:ℕ):ℝ)) atTop (𝓝 0) := by
  apply (tendsto_natCast_atTop_atTop.inv_tendsto_atTop).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  dsimp;push_cast;field_simp

end RenewableSelfRevision.Hardware.Trial

import RenewableSelfRevision.Commissioning.Schedule
import RenewableSelfRevision.JointLearning.Interval

noncomputable section
namespace RenewableSelfRevision.Commissioning
open Set Finset RenewableSelfRevision.Learning RenewableSelfRevision.Commit
open RenewableSelfRevision.Recovery.Tape
open scoped Classical

abbrev Readings := Index → ℚ
def board (s : Bool) (x : Axis.Cell) : Index := .inr (s,.inl x)
def endAt (s : Bool) (x : End) : Index := .inr (s,.inr x)
def base (s : Bool) (y : Readings) (j : Fin 4) := y (board s (none,j))
def lower (s : Bool) (r : ℚ) (y : Readings) (j : Fin 4) := base s y j-r
def risk (s : Bool) (r : ℚ) (y : Readings) :=
  1-max 0 (y (endAt s (true,.inl (false,false)))-r)
def delta (s : Bool) (r : ℚ) (y : Readings) (initial : Axis.Vector) (i : Fin 4) :=
  max 0 (initial i-lower s r y i)
def frozen (s : Bool) (r : ℚ) (y : Readings) (initial : Axis.Vector) (i : Fin 4) :=
  risk s r y * delta s r y initial i / ∑ j, delta s r y initial j
def slope (s : Bool) (h : ℚ) (y : Readings) := Axis.slope h (y ∘ board s)
def fitted (s : Bool) (r h : ℚ) (y : Readings) (initial : Axis.Vector) (b : Bool) :=
  -∑ i, frozen s r y initial i * slope s h y b i
def accepts (s : Bool) (x : Bool → ℚ) : Prop :=
  0 < (if s then x true else -x true) ∧ 0 < |x false / x true| ∧ |x false / x true| < 1/10

def real (x : Axis.Vector) : Four := fun i => x i
def sgn (s : Bool) := RenewableSelfRevision.Recovery.sign s
theorem unit (s : Bool) : |sgn s| = 1 := by cases s <;>norm_num [sgn,Recovery.sign]

variable {r h : ℚ} {s : Bool} {y : Readings} {I : Axis.Vector} {G : ℝ} {F : Index → ℝ}
def W (s : Bool) (r : ℚ) (y : Readings) (I : Axis.Vector) :=
  weights (risk s r y) (shortfall (real I) (real (lower s r y)))

theorem digital (s : Bool) (r h : ℚ) (y : Readings) (I : Axis.Vector) (b : Bool) :
    (fitted s r h y I b:ℝ) = gradient (W s r y I) (real (slope s h y b)) := by
  simp [fitted,frozen,delta,Learning.gradient,W,weights,shortfall,real]

structure Fit (s : Bool) (r h : ℚ) (y : Readings) (I : Axis.Vector)
    (J : Bool → Four) (G : ℝ) : Prop where
  direction : Direction (sgn s) (gradient (W s r y I) (J false)) (gradient (W s r y I) (J true)) G
  core : ∀ b, |gradient (W s r y I) (real (slope s h y b)) -
    gradient (W s r y I) (J b)| ≤ 3*G/40

theorem Fit.error {J : Bool → Four} (hf : Fit s r h y I J G) (b : Bool) :
    |gradient (W s r y I) (real (slope s h y b)) -
      gradient (W s r y I) (J b)| ≤ G/10 :=
  (hf.core b).trans (by linarith [hf.direction.bound])

theorem Fit.readable {J : Bool → Four} (hf : Fit s r h y I J G) :
    accepts s (fitted s r h y I) := by
  obtain ⟨ha,hb,hc⟩ := hf.direction.estimate (hf.error false) (hf.error true)
  rw [←digital] at ha
  rw [←digital,←digital] at hb hc
  refine ⟨?_,?_,?_⟩
  · cases s <;> norm_num [sgn,Recovery.sign] at ha ⊢ <;> exact_mod_cast ha
  · exact_mod_cast hb
  rw [←Rat.cast_lt (K:=ℝ)]
  push_cast
  exact hc

def sampled (F : Index → ℝ) (s : Bool) (r : ℚ) (y : Readings) :=
  ∀ i, |(y (board s i):ℝ)-F (board s i)| ≤ r

theorem interval (hm : sampled F s r y) (j : Fin 4) :
    F (board s (none,j))-real (lower s r y) j ∈ Icc 0 (2*(r:ℝ)) := by
  obtain ⟨ha,hb⟩ := abs_le.mp (hm (none,j))
  simp only [real,lower,base,Rat.cast_sub]
  constructor <;>linarith

theorem paid_fit {J : Bool → Four} (hh : 0 < (h:ℝ))
    (hu : (risk s r y:ℝ) ∈ Icc (0:ℝ) 1) (hm : sampled F s r y)
    (hd : Direction (sgn s) (gradient (W s r y I) (J false)) (gradient (W s r y I) (J true)) G)
    (hb : ∀ b i, |Axis.differ (F ∘ board s) h b i-J b i| ≤ G/20)
    (he : (r:ℝ) ≤ (h:ℝ)*(G/40)) : Fit s r h y I J G := by
  let q := shortfall (real I) (real (lower s r y))
  have hq := shortfall_nonneg (real I) (real (lower s r y))
  have hs : 0 ≤ ∑ j,q j := sum_nonneg (fun j _ => hq j)
  have hw : ∀ j, 0 ≤ W s r y I j := fun j => div_nonneg (mul_nonneg hu.1 (hq j)) hs
  have ht : ∑ j, W s r y I j ≤ 1 := by
    rcases hs.eq_or_lt with hz | hp
    · change ∑ j, weights _ q j ≤ 1
      simp [weights,←hz]
    exact (sum_weights _ q hp).trans_le hu.2
  refine ⟨hd,fun b => ?_⟩
  have hf (i : Fin 4) : |real (slope s h y b) i - J b i| ≤ 3*G/40 := by
    apply (abs_sub_le _ (Axis.differ (F ∘ board s) h b i) _).trans
    rw [show 3*G/40 = G/40+G/20 by ring]
    refine add_le_add ?_ (hb b i)
    simp only [real,slope,Commit.Axis.slope,Axis.differ,Function.comp_apply,Rat.cast_div,
      Rat.cast_sub,Rat.cast_mul,Rat.cast_ofNat]
    rw [←sub_div,abs_div,abs_of_pos (by positivity : 0 < 2*(h:ℝ)),div_le_iff₀ (by positivity)]
    obtain ⟨h₁,h₂⟩ := abs_le.mp (hm (some (b,true),i))
    obtain ⟨h₃,h₄⟩ := abs_le.mp (hm (some (b,false),i))
    rw [abs_le]
    constructor <;>linarith
  refine (weighted_error _ _ _ (fun _ => 3*G/40) hw hf).trans ?_
  rw [←sum_mul]
  exact mul_le_of_le_one_left (by linarith [hd.bound]) ht

end RenewableSelfRevision.Commissioning

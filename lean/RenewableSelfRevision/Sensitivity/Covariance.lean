import RenewableSelfRevision.Sensitivity.Stationary
import Mathlib.Data.Real.Sqrt

set_option autoImplicit false
noncomputable section
namespace RenewableSelfRevision.Sensitivity
open Markov Markov.Law Filter Finset Real
open scoped Topology
variable {S A : Type*} [Fintype A] [Fintype S]
  (J W : S → A → ℝ) (o : S) (Q : Law S A)

def centered (n : ℕ) (i : S) (w : List A) :=
  Q.accumulated J i w - expectation o Q n (Q.accumulated J)

def finiteCov (n : ℕ) := expectation o Q n (fun i w => centered J o Q n i w * centered W o Q n i w)

theorem exact_telescope (i : S) (w : List A) :
    Q.accumulated (innovation J o Q) i w =
      Q.accumulated J i w - w.length * mean J o Q +
      solution J o Q (Q.last i w) - solution J o Q i := by
  induction w generalizing i with
  | nil => simp [accumulated,last]
  | cons a w ih =>
    rw [accumulated,innovation,ih,accumulated,last,List.length_cons,Nat.cast_succ]
    ring

theorem bounded_endpoint :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, ∀ i w, List.length w = n →
      |centered J o Q n i w - Q.accumulated (innovation J o Q) i w| ≤ K := by
  obtain ⟨K,hK,h⟩ := finite_bound (solution J o Q)
  refine ⟨2*K,by positivity,?_⟩
  intro n i w hw
  rw [centered,stationary_sum,exact_telescope,hw]
  rw [abs_le]
  constructor <;> linarith [(abs_le.mp (h i)).1,(abs_le.mp (h i)).2,
    (abs_le.mp (h (Q.last i w))).1,(abs_le.mp (h (Q.last i w))).2]

theorem product_error {x y u v s K : ℝ} (hs : 1 ≤ s) (hu : |u-x| ≤ K) (hv : |v-y| ≤ K) :
    |s * (u*v - x*y)| ≤ x*x + y*y + 3*s^2*K^2 := by
  have hh (a b : ℝ) (hb : |b| ≤ K) : |s * a * b| ≤ a*a + s^2*K^2 := by
    have h1 : (s*b)^2 ≤ s^2*K^2 := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (by nlinarith [sq_abs b,abs_nonneg b]) (sq_nonneg _)
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (a+s*b),sq_nonneg (a-s*b)]
  have he : |s*(u-x)*(v-y)| ≤ s^2*K^2 := by
    rw [abs_mul,abs_mul,abs_of_pos (zero_lt_one.trans_le hs)]
    have hk := (abs_nonneg (u-x)).trans hu
    calc
      _ ≤ s*K*K := mul_le_mul (mul_le_mul_of_nonneg_left hu (by linarith))
        hv (abs_nonneg _) (by positivity)
      _ ≤ s^2*K^2 := by
        have hs2 : s ≤ s^2 := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_right hs2 (sq_nonneg K)]
  rw [show s * (u*v - x*y) = s*x*(v-y)+s*y*(u-x)+s*(u-x)*(v-y) by ring]
  exact (abs_add_le ..).trans ((add_le_add
    ((abs_add_le ..).trans (add_le_add (hh x _ hv) (hh y _ hu))) he).trans_eq (by ring))

theorem expectation_abs (n : ℕ) {F G : S → List A → ℝ}
    (h : ∀ i w, List.length w = n → |F i w| ≤ G i w) :
    |expectation o Q n F| ≤ expectation o Q n G := by
  apply abs_le.mpr
  rw [neg_le,← map_neg]
  exact ⟨expectation_mono o Q n fun i w hw => neg_le.mp (abs_le.mp (h i w hw)).1,
    expectation_mono o Q n fun i w hw => (abs_le.mp (h i w hw)).2⟩

theorem covariance_error :
    ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
      |finiteCov J W o Q n / n - covariance J W o Q| ≤ C / √n := by
  obtain ⟨K,_,hK⟩ := bounded_endpoint J o Q
  obtain ⟨L,_,hL⟩ := bounded_endpoint W o Q
  let D := max K L
  let C := covariance J J o Q + covariance W W o Q + 3*D^2
  refine ⟨C,?_⟩
  intro n hn
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hp := zero_lt_one.trans_le hn'
  have hs := Real.one_le_sqrt.mpr hn'
  let X := Q.accumulated (innovation J o Q)
  let Y := Q.accumulated (innovation W o Q)
  let U := centered J o Q n
  let V := centered W o Q n
  have h : |expectation o Q n ((√n) •
      ((fun i w => U i w * V i w) - (fun i w => X i w * Y i w)))| ≤
      expectation o Q n ((fun i w => X i w * X i w) + (fun i w => Y i w * Y i w) +
        (fun _ _ => 3*(√n)^2*D^2)) := by
    refine expectation_abs o Q n fun i w hw => ?_
    exact product_error hs ((hK n i w hw).trans (le_max_left _ _))
      ((hL n i w hw).trans (le_max_right _ _))
  rw [map_smul,map_sub,map_add,map_add,expectation_const,smul_eq_mul] at h
  unfold X Y U V at h
  rw [cross_exact,cross_exact,cross_exact,Real.sq_sqrt hp.le] at h
  change |√n * (finiteCov J W o Q n - n * covariance J W o Q)| ≤ _ at h
  rw [abs_mul,abs_of_pos (zero_lt_one.trans_le hs)] at h
  rw [div_sub' (show (n:ℝ) ≠ 0 from hp.ne'),abs_div,abs_of_pos hp,div_le_div_iff₀ hp
    (zero_lt_one.trans_le hs),mul_comm _ (√n)]
  exact h.trans_eq (by unfold C; ring)

theorem covariance_limit :
    Tendsto (fun n : ℕ => finiteCov J W o Q n / n) atTop (𝓝 (covariance J W o Q)) := by
  obtain ⟨C,h⟩ := covariance_error J W o Q
  have hs : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (b^2))] with n hn
    exact (le_abs_self b).trans ((Real.sqrt_sq_eq_abs _).symm.trans_le (Real.sqrt_le_sqrt hn))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((tendsto_const_nhds (x := C)).div_atTop hs)
    (Eventually.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  simpa only [Real.norm_eq_abs] using h n hn

end RenewableSelfRevision.Sensitivity

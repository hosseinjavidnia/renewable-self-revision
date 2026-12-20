import RenewableSelfRevision.Predictor.Filter

noncomputable section
namespace RenewableSelfRevision.Response
open Filter Topology Set Real Finset
open scoped Classical
open RenewableSelfRevision.Predictor
open scoped Matrix Matrix.Norms.Operator NNReal
variable {S : Type*} [Fintype S]

def killed (G : Set S) (Q : Matrix S S ℝ) : Matrix G G ℝ :=
  Q.submatrix Subtype.val Subtype.val

theorem killed_ok (G : Set S) {Q : Matrix S S ℝ} (h : Killed Q) : Killed (killed G Q) := by
  refine ⟨fun i j ne => h.off _ _ (fun he => ne (Subtype.ext he)),fun i => ?_⟩
  have hh := Fintype.sum_subtype_add_sum_subtype (fun j => j ∈ G) (Q i)
  have he : 0 ≤ ∑ j : {x // x ∉ G}, Q i j := by
    refine sum_nonneg fun j _ => h.off _ _ fun e => j.2 ?_
    exact e ▸ i.2
  exact (le_add_of_nonneg_right he).trans (hh.le.trans (h.rows _))

variable {G : Set S} {ν η : S → ℝ} {K L : Matrix G G ℝ}

def live (G : Set S) (K : Matrix G G ℝ) (i : S) :=
  if h : i ∈ G then (K *ᵥ 1) ⟨i,h⟩ else 0

def safe (ν : S → ℝ) (G : Set S) (K : Matrix G G ℝ) :=
  ∑ i, ν i * live G K i

theorem safe_eq (ν : S → ℝ) (G : Set S) (K : Matrix G G ℝ) :
    safe ν G K = alive (fun i : G => ν i) K := by
  rw [alive_eq,payoff,safe,← Fintype.sum_subtype_add_sum_subtype (fun j => j ∈ G)]
  have he : (∑ i : {x // x ∉ G}, ν i * live G K i) = 0 := by
    refine sum_eq_zero fun i _ => ?_
    simp only [live,dif_neg i.2,mul_zero]
  rw [he,add_zero]
  exact sum_congr rfl fun i _ => by simp [live,i.2]

theorem live_range (h : Subkernel K) (i : S) : live G K i ∈ Icc (0:ℝ) 1 := by
  rw [live]
  split
  · exact h.maps (fun j => ⟨zero_le_one,le_rfl⟩) _
  exact left_mem_Icc.mpr zero_le_one

theorem safe_tv (hn : Law ν) (he : Law η) (h : Subkernel K) :
    |safe ν G K - safe η G K| ≤ tv ν η := by
  simpa only [safe,payoff,Matrix.one_mulVec] using
    (payoff_tv hn he (P:=(1:Matrix S S ℝ)) Subkernel.id (live_range h))

theorem safe_norm (he : Law η) : |safe η G K - safe η G L| ≤ ‖K-L‖ := by
  rw [safe,safe,←sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum (g:=fun i => η i*‖K-L‖)
    (fun i _ => ?_)).trans_eq (by rw [←sum_mul,he.sum,one_mul]))
  rw [←mul_sub,abs_mul,abs_of_nonneg (he.nn i)]
  refine mul_le_mul_of_nonneg_left ?_ (he.nn i)
  by_cases hh : i ∈ G
  · have hb : ‖(1:G → ℝ)‖ ≤ 1 :=
      (pi_norm_le_iff_of_nonneg zero_le_one).mpr (fun i => by simp)
    have hu := (norm_le_pi_norm ((K-L)*ᵥ1) (⟨i,hh⟩ : G)).trans
      ((Matrix.linfty_opNorm_mulVec _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hb))
    simpa [live,hh,Matrix.sub_mulVec] using hu
  simp [live,hh]

theorem safe_bound (hn : Law ν) (he : Law η) (h : Subkernel K) (L : Matrix G G ℝ) :
    |safe ν G K - safe η G L| ≤ tv ν η + ‖K-L‖ :=
  (abs_sub_le _ (safe η G K) _).trans (add_le_add (safe_tv hn he h) (safe_norm he))

theorem safe_flow (hn : Law ν) (he : Law η) {Q R : Matrix G G ℝ} (hq : Killed Q)
    (hr : Killed R) {t : ℝ} (ht : 0 ≤ t) :
    |safe ν G (flow Q t) - safe η G (flow R t)| ≤ tv ν η + t*‖Q-R‖ :=
  (safe_bound hn he (hq.subkernel ht) _).trans
    (add_le_add le_rfl (perturb hq hr ht))


theorem safe_latency (hn : Law ν) (he : Law η) {Q R U V : Matrix G G ℝ}
    (hq : Killed Q) (hr : Killed R) (hu : Killed U) (hv : Killed V)
    {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    |safe ν G (flow Q t * flow U s) - safe η G (flow R t * flow V s)| ≤
      tv ν η + (t*‖Q-R‖+s*‖U-V‖) := by
  refine (safe_bound hn he ((hq.subkernel ht).mul (hu.subkernel hs)) _).trans
    (add_le_add le_rfl ?_)
  refine (norm_sub_le_norm_sub_add_norm_sub _ (flow R t * flow U s) _).trans
    (add_le_add ?_ ?_)
  · rw [←sub_mul]
    exact (norm_mul_le ..).trans ((mul_le_of_le_one_right (norm_nonneg _)
      (hu.subkernel hs).norm).trans (perturb hq hr ht))
  rw [←mul_sub]
  exact (norm_mul_le ..).trans ((mul_le_of_le_one_left (norm_nonneg _)
    (hr.subkernel ht).norm).trans (perturb hu hv hs))

theorem safe_gate {p q x y a b : ℝ} (hp : |p-x| ≤ a) (hq : |q-y| ≤ b) (h : x+a < y-b) :
    p < q := by linarith [(abs_le.mp hp).2,(abs_le.mp hq).1]

theorem full_range {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) :
    ¬a < 0 ∧ ¬1 < b := ⟨ha.not_gt,hb.not_gt⟩

theorem mean_success_conflict :
    let sure : Bool → ℝ := fun i => if i then 1 else 0
    let risk : Bool → ℝ := fun i => if i then 4/5 else 1/5
    let G : Set Bool := {true}
    Law sure ∧ Law risk ∧
      payoff sure 1 (fun i => if i then 1/10 else -1) <
        payoff risk 1 (fun i => if i then 1 else -1) ∧
      safe risk G 1 < safe sure G 1 := by
  dsimp only
  refine ⟨⟨by intro i;cases i <;> norm_num,by norm_num⟩,
    ⟨by intro i;cases i <;> norm_num,by norm_num⟩,?_,?_⟩ <;>
    norm_num [payoff,safe,live]

theorem submass_not_tv :
    let q : Bool → ℝ := fun i => if i then 0 else 1
    let p : Bool → ℝ := fun i => if i then 1 else 0
    let G : Set Bool := {true}
    tv (fun i : G => q i) (fun i : G => p i) <
      |safe q G 1 - safe p G 1| := by
  norm_num [tv,safe,live]

end RenewableSelfRevision.Response

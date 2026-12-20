import RenewableSelfRevision.Supply.Immediate
import RenewableSelfRevision.Supply.Table
import RenewableSelfRevision.Supply.Suppression

noncomputable section
namespace RenewableSelfRevision.Supply
open Finset Matrix Sparse Filter Topology Set
open scoped Classical
variable {b u q v l d : ℝ} {M k : ℕ} {L : ℕ → ℝ}
  {S : Type} [Fintype S] [DecidableEq S] {K J : Matrix S S ℝ}

theorem power_to_rate {f : ℕ → ℝ} {c C : ℝ} (hc : 0 < c) (hC : 0 < C) (hv : 0 ≤ v)
    (h : ∀ n : ℕ, c*v^n ≤ f n ∧ f n ≤ C*(1+(n:ℝ))^k*v^n) :
    Tendsto (fun n : ℕ => f n ^ (1/(n:ℝ))) atTop (𝓝 v) := by
  have hh : Tendsto (fun n : ℕ => ((1+(n:ℝ))^k)^(1/(n:ℝ))) atTop (𝓝 1) := by
    have hu := (log_poly_limit one_pos k).rexp
    simp only [one_mul,Real.exp_zero] at hu
    exact hu.congr fun n => by rw [Real.rpow_def_of_pos (by positivity),mul_one_div]
  have hu := hh.mul (Perron.Block.root_geometric hC hv)
  rw [one_mul] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (Perron.Block.root_geometric hc hv) hu (fun n =>
    Real.rpow_le_rpow (by positivity) (h n).1 (by positivity)) (fun n => ?_)
  rw [←Real.mul_rpow (by positivity) (by positivity),mul_left_comm,←mul_assoc]
  exact Real.rpow_le_rpow ((mul_nonneg hc.le (pow_nonneg hv _)).trans (h n).1) (h n).2
    (by positivity)

theorem strict_rate (hb : 0 < b) (hu : u ∈ Ioo (0:ℝ) 1) (hq : q ∈ Ioo (0:ℝ) 1)
    (hv : 0 < v) (hL : powerBounds L v k) (M : ℕ) (i : Bin M) :
    Perron.Block.factor (fun n => strictPay b u q M n i L) = rho (hard b u q v M) := by
  obtain ⟨c,C,hc,hC,hh⟩ := strict_power hb hu hq hv hL M
  exact (power_to_rate hc hC (peak_nn _ _) (hh i)).limsup_eq

omit [DecidableEq S] in
theorem protected_rate (nn : NN K) (hu : 0 ≤ u) (hq : 0 ≤ q) :
    rho ((u*q) • K) = u*q*rho K := scales nn (mul_nonneg hu hq)

theorem all_changed (nn : NN J) (hu : 0 ≤ u) (hq : 0 ≤ q) (hl : 0 ≤ l)
    (hh : ∀ i, l/2 ≤ (J *ᵥ 1) i) (n : ℕ) (i : S) :
    (u*q*l/2)^n ≤ ((((u*q) • J)^n) *ᵥ 1) i := by
  have he : (u*q*l/2) • (1:S → ℝ) ≤ ((u*q) • J) *ᵥ 1 := by
    rw [smul_mulVec]
    intro i
    simp only [Pi.smul_apply,smul_eq_mul,Pi.one_apply,mul_one,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (hh i) (mul_nonneg hu hq)
  simpa using subvector (scaled nn (mul_nonneg hu hq)) (by positivity) he n i

theorem one_strict (b u q v : ℝ) :
    hard b u q v 0 0 0 = (1-u)*b+u*q*v := by
  have hh := hard_row b u q v 0 0 (fun _ => 1)
  simp [mulVec,dotProduct,rest,birth] at hh
  rw [sum_eq_single 0 (fun j _ hj => False.elim (hj (Fin.ext (by have := j.isLt; omega)))) (by simp)] at hh
  linarith

theorem half_price (hu : u ∈ Icc (0:ℝ) 1) (hq : q ∈ Icc (0:ℝ) 1)
    (hb : b ≤ d) (hk : ∀ i, (K *ᵥ 1) i ≤ d) (hj : ∀ i, l/2 ≤ (J *ᵥ 1) i)
    (s : Bool × S) :
    (slotPrice K J b u q (1/2) *ᵥ 1) s ≤ max b (d-u*q*l/4) := by
  obtain ⟨c,i⟩ := s
  rw [slotPrice_mul,slots_mul]
  cases c
  · simp only [Bool.false_eq_true,ite_false,Pi.one_apply,mul_one,sub_zero]
    linarith [le_max_left b (d-u*q*l/4)]
  have he := mul_le_mul_of_nonneg_left (hj i) (mul_nonneg hu.1 hq.1)
  have hh := mul_le_mul_of_nonneg_left (hk i) hu.1
  have hl := mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hu.2)
  simp only [if_true,Pi.one_apply,mul_one,show (fun _ : S => (1:ℝ)) = 1 from rfl]
  refine le_trans ?_ (le_max_right ..)
  linarith

theorem higher_supply :
    (0.22:ℝ)*0.40 > 0.02*0.951 ∧ (0.98:ℝ)*0.501 < 0.78*0.79 ∧
    (0.60:ℝ)*0.501 < 0.40*0.79 ∧
    (0.60:ℝ)*0.79 > 0.42 ∧ (0.60:ℝ)*0.91 > 0.501 ∧
    (2:ℝ)*(0.820-0.79) < 0.79-0.42 ∧ (2:ℝ)*(0.951-0.91) < 0.91-0.501 ∧
    (0.5:ℝ)*0.98+0.5*0.22=0.60 ∧ (0.5:ℝ)*0.22+0.5*0.98=0.60 := by norm_num

end RenewableSelfRevision.Supply

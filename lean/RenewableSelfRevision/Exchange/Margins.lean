import RenewableSelfRevision.Exchange.Race
import RenewableSelfRevision.Learning.Weighted

noncomputable section
namespace RenewableSelfRevision.Exchange
open Filter Topology Set Real Finset
open scoped Classical
open RenewableSelfRevision.Learning

abbrev Rows := Fin 4 → ℝ

def margins (W w : ℕ) (i : Fin 4) : ℝ := if i=0 then (w+1:ℝ)/(W+2) else 1

def mean (S : ℝ) (v : Rows) (i : Fin 4) : ℝ := -1+S*(1+v i)

def volume (w v : Rows) : ℝ := ∑ i, w i * (1+v i)

variable {r B C W w : ℕ} {S u : ℝ} {a v b : Rows}

theorem conditioned (S : ℝ) (v : Rows) (i : Fin 4) :
    S * v i + (1-S) * (-1) = mean S v i := by unfold mean; ring

theorem vital (i : Fin 4) (hv : -1 < v i) :
    0 ≤ mean S v i ↔ (1+v i)⁻¹ ≤ S := by
  rw [inv_eq_one_div,div_le_iff₀ (by linarith : 0 < 1+v i)]
  unfold mean
  constructor <;> intro <;> linarith

theorem constructor_lower (h : ∀ i, b i ≤ mean S (margins W w) i) :
    (1+mean S (margins W w) 1)/2 = S ∧ (1+b 1)/2 ≤ S := by
  have hb := h 1
  norm_num [margins,mean] at hb ⊢
  linarith

theorem scale (hw : w ≤ W) (i : Fin 4) :
    margins W w i ∈ Ioc (0:ℝ) 1 := by
  by_cases hi : i=0
  · rw [margins,if_pos hi]
    refine ⟨by positivity, (div_le_one (by positivity)).mpr ?_⟩
    linarith [show (w:ℝ) ≤ W by exact_mod_cast hw]
  simp [margins,hi]

theorem paid_shortfall (hr : B < r) (hc : C ≤ B) (hw : 4*r+B ≤ W) (e : Bool)
    (hs : S < 1) (hb : ∀ i, b i ≤ mean S (margins W (residual r B C e)) i)
    (i : Fin 4) : 0 < shortfall (margins W (3*r+B)) b i := by
  have hsmall := (storage hr hc hw e).2.2.2.2.2.1
  have he : margins W (residual r B C e) i ≤ margins W (3*r+B) i := by
    unfold margins
    split
    · gcongr
    · exact le_rfl
  have hp := (scale (show residual r B C e ≤ W by omega) i).1
  apply lt_max_of_lt_right
  have hi := hb i
  unfold mean at hi
  linarith [mul_lt_mul_of_pos_right hs (show 0 < 1+margins W (residual r B C e) i by linarith)]

theorem positive_weights (hr : B < r) (hc : C ≤ B) (hw : 4*r+B ≤ W) (e : Bool)
    (hs : S < 1) (hb : ∀ i, b i ≤ mean S (margins W (residual r B C e)) i)
    (ht : u ≤ S) :
    let q := shortfall (margins W (3*r+B)) b
    let ω := weights (1-u) q
    (∀ i, 0 < ω i) ∧ (∑ i, ω i) = 1-u ∧ 0 < 1-u := by
  intro q ω
  have hq : ∀ i, 0 < q i := paid_shortfall hr hc hw e hs hb
  have hh : 0 < ∑ i, q i := sum_pos (fun i _ => hq i) univ_nonempty
  have hu : 0 < 1-u := by linarith
  exact ⟨fun i => div_pos (mul_pos hu (hq i)) hh,sum_weights _ _ hh,hu⟩

theorem volume_mem (ha : ∀ i, 0 < a i) (hw : w ≤ W) :
    0 < volume a (margins W w) ∧ volume a (margins W w)/(∑ i, a i) ∈ Icc (1:ℝ) 2 := by
  have hu := sum_pos (s := univ) (fun i _ => ha i) univ_nonempty
  have hl : ∑ i, a i ≤ volume a (margins W w) := sum_le_sum fun i _ =>
    le_mul_of_one_le_right (ha i).le (by linarith [(scale hw i).1])
  have hg : volume a (margins W w) ≤ 2 * ∑ i, a i := by
    rw [mul_sum]
    exact sum_le_sum fun i _ => by
      rw [mul_comm (a i)]
      exact mul_le_mul_of_nonneg_right (by linarith [(scale hw i).2]) (ha i).le
  exact ⟨hu.trans_le hl, (one_le_div hu).mpr hl,(div_le_iff₀ hu).mpr hg⟩

theorem volume_gap (hc : C ≤ B) (a : Rows) (W r : ℕ) :
    volume a (margins W (residual r B C false)) -
    volume a (margins W (residual r B C true)) = a 0 * (r/(W+2:ℝ)) := by
  simp [volume,residual,margins,Fin.sum_univ_succ,Nat.cast_sub hc,
    Nat.cast_sub (show C ≤ r+B by omega)]
  ring

theorem normalized_gap (hr : B < r) (hc : C ≤ B) (hw : 4*r+B ≤ W) (ha : ∀ i, 0 < a i) :
    volume a (margins W (residual r B C false))/(∑ i,a i) -
      volume a (margins W (residual r B C true))/(∑ i,a i) ∈ Ioo (0:ℝ) (1/4) := by
  rw [← sub_div,volume_gap hc]
  have hu := sum_pos (s := univ) (fun i _ => ha i) univ_nonempty
  have h0 := ha 0
  have h1 : a 0 ≤ ∑ i, a i :=
    single_le_sum (f := a) (fun i _ => (ha i).le) (mem_univ 0)
  have hlo : 0 < r := by omega
  have hh : (r:ℝ)/(W+2) < 1/4 := (div_lt_iff₀ (by positivity)).mpr (by
    linarith [show 4*(r:ℝ) ≤ W by exact_mod_cast (show 4*r ≤ W by omega)])
  refine ⟨by positivity,(div_lt_iff₀ hu).mpr ?_⟩
  rw [mul_comm (1/4:ℝ)]
  exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos h1 hh (by positivity) hu

end RenewableSelfRevision.Exchange


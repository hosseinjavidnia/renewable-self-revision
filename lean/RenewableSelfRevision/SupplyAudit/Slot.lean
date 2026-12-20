import RenewableSelfRevision.SupplyAudit.Passage

noncomputable section
namespace RenewableSelfRevision.Supply.Inlet
open Matrix Sparse Finset Filter Topology Set
open scoped Classical
variable {S : Type} [Fintype S] [DecidableEq S] {K : Matrix S S ℝ} {ν : S → ℝ}
  {b u q v s : ℝ} {M : ℕ}

variable (nn : NN K) (hb : 0 < b) (hu : u ∈ Ioo (0:ℝ) 1) (hq : q ∈ Ioo (0:ℝ) 1)

omit [DecidableEq S] in
theorem interval {l d : ℝ} (nn : NN K) (hn : ∃ i, 0 < ν i) (hd : 0 ≤ d)
    (lo : ∀ i, active K ν i → l ≤ (K *ᵥ 1) i)
    (hi : ∀ i, active K ν i → (K *ᵥ 1) i ≤ d) :
    l ≤ peak K ν ∧ peak K ν ≤ d := by
  obtain ⟨i,hi'⟩ := hn
  exact ⟨lower (w:=1) nn ⟨i,⟨i,hi',.refl⟩,one_pos⟩ (fun j hj => by simpa using lo j hj),
    upper (v:=1) nn (fun _ => one_pos) hd (fun j hj => by simpa using hi j hj)⟩

def ready (M : ℕ) (x : Bin M × S) : ℝ := if x.1 = Fin.last M then 1 else 0
def total (K : Matrix S S ℝ) (ν : S → ℝ) (b u q : ℝ) {M : ℕ} (h : Bin M)
    (v : Bin M × S → ℝ) (n : ℕ) :=
  ∑ i, ν i * ((kernel K b u q M ^ n) *ᵥ v) (h,i)

include nn hb hu hq

theorem top (hm : 0 < M) (h : Bin M) (hν : 0 ≤ ν) (hr : b < peak K ν) :
    powerBounds (total K ν b u q h 1) (rho (stock b u q (peak K ν) M)) (exponent K ν) := by
  have he : total K ν b u q h 1 = served b u q (survival K ν) M h.val :=
    funext fun n => row_initial K b u q M ν n h
  rw [he]
  exact served_power hb hu hq hr (powered_order nn hν (hb.trans hr)) hm (Nat.le_of_lt_succ h.isLt)

theorem reserve (h : Bin M) (hν : 0 ≤ ν) (n : ℕ) :
    ((1-u)*q*b)^M * total K ν b u q h 1 n ≤ total K ν b u q h (ready M) (n+M) := by
  have km := kernel_nn nn hb hu hq M
  have ha : ((1-u)*q*b)^M • (1 : Bin M × S → ℝ) ≤
      kernel K b u q M ^ M *ᵥ ready M := by
    rintro ⟨g,i⟩
    rw [mulVec,dotProduct]
    refine le_trans ?_ (single_le_sum (fun j _ => mul_nonneg (pow_nn km M _ j)
      (show 0 ≤ ready M j by unfold ready; split <;> simp)) (mem_univ (Fin.last M,i)))
    simpa [ready] using full nn hb hu hq g i
  have ht := monotone_vec (pow_nn km n) ha
  rw [mulVec_smul,mulVec_mulVec,←pow_add] at ht
  rw [total,total,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (ht (h,i)) (hν i)

theorem filled (hm : 0 < M) (h : Bin M) (hν : 0 ≤ ν) (hr : b < peak K ν) :
    comparable (total K ν b u q h (ready M))
      (comparisonTerm (exponent K ν) (rho (stock b u q (peak K ν) M))) := by
  let r := rho (stock b u q (peak K ν) M)
  let a := ((1-u)*q*b)^M
  let k := exponent K ν
  obtain ⟨c,C,hc,hC,hbnd⟩ := top nn hb hu hq hm h hν hr
  have hp : 0 < r := hb.trans (stock_gap hb hu hq hr hm).1
  have hpa : 0 < a := pow_pos (mul_pos (mul_pos (sub_pos.mpr hu.2) hq.1) hb) M
  have hm' : 0 < (1+(M:ℝ))^k * r^M := by positivity
  refine ⟨a*c/((1+(M:ℝ))^k * r^M),C,div_pos (mul_pos hpa hc) hm',hC,?_⟩
  filter_upwards [eventually_ge_atTop M] with n hn
  constructor
  · obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le' hn
    refine le_trans ?_ (reserve nn hb hu hq h hν t)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hbnd t).1 hpa.le)
    change a*c/_ * ((1+((t+M:ℕ):ℝ))^k * r^(t+M)) ≤ a * (c*(1+(t:ℝ))^k * r^t)
    have h1 : 1+((t+M:ℕ):ℝ) ≤ (1+(t:ℝ))*(1+(M:ℝ)) := by push_cast; nlinarith
    rw [div_mul_eq_mul_div,div_le_iff₀ hm',pow_add]
    refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) h1 k) (by positivity)) (mul_pos hpa hc).le) ?_
    rw [mul_pow]
    exact le_of_eq (by ring)
  · have hm0 := monotone_vec (pow_nn (kernel_nn nn hb hu hq M) n)
      (show ready M ≤ (1 : Bin M × S → ℝ) by intro x; unfold ready; split <;> simp)
    exact (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hm0 (h,i)) (hν i)).trans
      ((hbnd n).2.trans_eq (mul_assoc ..))

end RenewableSelfRevision.Supply.Inlet

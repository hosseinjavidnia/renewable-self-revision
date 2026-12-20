import Mathlib.Algebra.BigOperators.Field
import RenewableSelfRevision.Certificates.Kernel
import RenewableSelfRevision.Triangle.Physical

noncomputable section
namespace RenewableSelfRevision.Certificates
open Finset RenewableSelfRevision.Triangle RenewableSelfRevision.Triangle.Act
open scoped Classical

def region (b : ℕ) := ((range (b+1)) ×ˢ (range (b+1))).filter (Valid b)

@[simp] theorem region_mem {b : ℕ} {s : State} : s ∈ region b ↔ Valid b s := by
  simp [region, Valid]
  omega

@[simp] theorem origin (b : ℕ) : full ∈ region b := region_mem.mpr (full_valid b)

def edge (q : ℝ) (s t : State) :=
  (∑ a ∈ alphabet, if step s a = t then q^spill s a else 0) / 4

def side (q : ℝ) (i j : ℕ) :=
  (if i+1=j then (1:ℝ) else 0) + (if i-1=j then q^(if i=0 then (1:ℕ) else 0) else 0)

theorem side_symm (q : ℝ) (i j : ℕ) : side q i j = side q j i := by
  cases i <;> cases j <;> simp [side,eq_comm]
  rw [add_comm]

theorem edge_split (q : ℝ) (s t : State) : edge q s t =
    ((if s.2=t.2 then side q s.1 t.1 else 0) +
     (if s.1=t.1 then side q s.2 t.2 else 0)) / 4 := by
  obtain ⟨i,j⟩ := s
  obtain ⟨x,y⟩ := t
  by_cases a : i=x <;> by_cases b : j=y <;>
    simp [edge,side,alphabet,step,spill,a,b,add_comm]

theorem edge_symm (q : ℝ) (s t : State) : edge q s t = edge q t s := by
  rw [edge_split,edge_split,side_symm q s.1,side_symm q s.2]
  simp only [eq_comm]

theorem edge_nonneg {q : ℝ} (hq : 0 ≤ q) (s t : State) : 0 ≤ edge q s t := by
  unfold edge
  apply div_nonneg _ (by norm_num)
  exact sum_nonneg fun _ _ => by split <;> positivity

theorem edge_kernel (b : ℕ) (q : ℝ) (v : State → ℝ) (s : State) :
    applyK (region b) (edge q) v s = kernel b q v s := by
  unfold applyK edge kernel
  simp only [div_mul_eq_mul_div, ← sum_div, sum_mul]
  rw [sum_comm]
  congr 1
  refine sum_congr rfl fun a _ => ?_
  simp only [ite_mul,zero_mul, sum_ite_eq, region_mem, single]

theorem edge_substochastic (b : ℕ) {q : ℝ} (h₀ : 0 ≤ q) (h₁ : q ≤ 1) (s : State) :
    ∑ t ∈ region b, edge q s t ≤ 1 := by
  have e := edge_kernel b q (fun _ => 1) s
  simp only [applyK,mul_one] at e
  rw [e, kernel, div_le_iff₀ (by norm_num)]
  refine le_trans (sum_le_sum (g:=fun _ => (1:ℝ)) fun a _ => ?_) ?_
  · unfold single
    split
    · simpa only [mul_one] using (pow_le_one₀ h₀ h₁ (n:=spill s a))
    · norm_num
  · norm_num [show alphabet.card = 4 by decide]

theorem transfer {b : ℕ} (q : ℝ) (v : State → ℝ) (n : ℕ) (s : State) (hs : Valid b s) :
    advance (region b) (edge q) n v s = volume b q v s n / 4^n := by
  induction n generalizing s with
  | zero => simp [advance,volume_zero hs]
  | succ n ih =>
    rw [advance,volume_succ hs,pow_succ,← edge_kernel]
    unfold applyK
    calc
      _ = (∑ j ∈ region b, edge q s j * volume b q v j n) / 4^n := by
        rw [sum_div]
        refine sum_congr rfl fun j hj => ?_
        rw [ih _ (region_mem.mp hj), mul_div_assoc]
      _ = _ := by ring

/-- Component inequalities to be checked at each site. No eigenvector formula. -/
structure Cert (b : ℕ) (q : ℝ) where
  v : State → ℝ
  l : ℝ
  u : ℝ
  c : ℝ
  l_pos : 0 < l
  u_pos : 0 < u
  c_pos : 0 < c
  floor : ∀ s, Valid b s → c ≤ v s
  lower : ∀ s, Valid b s → l * v s ≤ kernel b q v s
  upper : ∀ s, Valid b s → kernel b q v s ≤ u * v s

namespace Cert
variable {b : ℕ} {q : ℝ} (C : Cert b q)

def A := alpha C.v full C.c
def B := beta (region b) C.v full

theorem vpos (s : State) (h : Valid b s) : 0 < C.v s := C.c_pos.trans_le (C.floor _ h)
theorem Apos : 0 < C.A := div_pos (C.vpos _ (full_valid b)) C.c_pos
theorem Bpos : 0 < C.B := beta_pos (origin b) (C.vpos _ (full_valid b))

theorem return_volume (hq : 0 ≤ q) (m : ℕ) :
    C.B * C.l^(m+m) ≤ volume b q (point full) full (m+m) / 4^(m+m) := by
  rw [← transfer q _ _ _ (full_valid b)]
  apply return_lower (origin b) (fun i _ j _ => edge_symm q i j)
    (fun i _ j _ => edge_nonneg hq i j) C.l_pos.le (C.vpos _ (full_valid b))
  intro i hi
  rw [edge_kernel]
  exact C.lower i (region_mem.mp hi)

theorem total_volume (hq : 0 ≤ q) (t : ℕ) :
    volume b q (fun _ => 1) full t / 4^t ≤ C.A * C.u^t := by
  rw [← transfer q _ _ _ (full_valid b)]
  apply total_upper (fun i _ j _ => edge_nonneg hq i j) C.u_pos.le _ C.c_pos
    (fun i hi => C.floor i (region_mem.mp hi)) t full (origin b)
  intro i hi
  rw [edge_kernel]
  exact C.upper i (region_mem.mp hi)

end Cert
end RenewableSelfRevision.Certificates

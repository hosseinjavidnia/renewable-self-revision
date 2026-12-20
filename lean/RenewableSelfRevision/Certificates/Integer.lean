import RenewableSelfRevision.Certificates.Costs

/-!
Expose all finite side conditions as multiplication and addition on naturals.
The optional concrete checks use kernel reduction, not native evaluation.
-/
namespace RenewableSelfRevision.Certificates
open Finset RenewableSelfRevision.Triangle RenewableSelfRevision.Triangle.Act

def offer (b z : ℕ) (v : State → ℕ) (s : State) (a : Act) : ℕ :=
  if Valid b (step s a) then z ^ spill s a * v (step s a) else 0

def row (b z : ℕ) (v : State → ℕ) (s : State) : ℕ :=
  offer b z v s takeL + offer b z v s takeR + offer b z v s addL + offer b z v s addR

theorem cast_offer (b z : ℕ) (v : State → ℕ) (s : State) (a : Act) :
    (offer b z v s a : ℝ) = single b z (fun i => (v i:ℝ)) s a := by
  by_cases h : Valid b (step s a) <;> simp [offer,single,h]

theorem cast_row (b z : ℕ) (v : State → ℕ) (s : State) :
    kernel b z (fun i => (v i:ℝ)) s = (row b z v s : ℝ) / 4 := by
  simp only [kernel_four,row,Nat.cast_add,cast_offer]

def tally (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => tally f n + f n

theorem tally_sum (f : ℕ → ℕ) (n : ℕ) : tally f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [tally]
  | succ n ih => rw [tally,ih,sum_range_succ]

def squares (b : ℕ) (v : State → ℕ) := tally
  (fun i => tally (fun j => if Valid b (i,j) then (v (i,j))^2 else 0) (b+1)) (b+1)

theorem cast_squares (b : ℕ) (v : State → ℕ) :
    sqNorm (region b) (fun i => (v i:ℝ)) = (squares b v:ℝ) := by
  simp only [sqNorm,region,sum_filter,sum_product,squares,tally_sum,Nat.cast_sum,
    Nat.cast_ite,Nat.cast_pow,Nat.cast_zero]

structure Entry (b z : ℕ) where
  lo : ℕ
  hi : ℕ
  d : ℕ
  orig : ℕ
  least : ℕ
  norm : ℕ
  v : State → ℕ

namespace Entry
variable {b z : ℕ} (X : Entry b z)

abbrev checks :=
  0 < X.lo ∧ 0 < X.hi ∧ 0 < X.d ∧ 0 < X.least ∧ X.d ≤ 2*X.hi ∧
  X.v full = X.orig ∧ squares b X.v = X.norm ∧
  ∀ i j : Fin (b+1), Valid b (i.val,j.val) →
    X.least ≤ X.v (i.val,j.val) ∧
    4 * X.lo * X.v (i.val,j.val) ≤ X.d * row b z X.v (i.val,j.val) ∧
    X.d * row b z X.v (i.val,j.val) ≤ 4 * X.hi * X.v (i.val,j.val)

theorem site (h : X.checks) (s : State) (hs : Valid b s) :
    X.least ≤ X.v s ∧ 4 * X.lo * X.v s ≤ X.d * row b z X.v s ∧
    X.d * row b z X.v s ≤ 4 * X.hi * X.v s := by
  obtain ⟨i,j⟩ := s
  change i+j ≤ b at hs
  exact h.2.2.2.2.2.2.2 ⟨i,by omega⟩ ⟨j,by omega⟩ hs

noncomputable def cert (h : X.checks) : Cert b (z:ℝ) where
  v := fun i => X.v i
  l := (X.lo:ℝ) / X.d
  u := (X.hi:ℝ) / X.d
  c := X.least
  l_pos := div_pos (by exact_mod_cast h.1) (by exact_mod_cast h.2.2.1)
  u_pos := div_pos (by exact_mod_cast h.2.1) (by exact_mod_cast h.2.2.1)
  c_pos := by exact_mod_cast h.2.2.2.1
  floor := fun s hs => by exact_mod_cast (X.site h s hs).1
  lower := by
    intro s hs
    have d : 0 < (X.d:ℝ) := by exact_mod_cast h.2.2.1
    have low : (4:ℝ) * X.lo * X.v s ≤ (X.d:ℝ) * row b z X.v s := by
      exact_mod_cast (X.site h s hs).2.1
    rw [cast_row]
    field_simp
    linarith only [low]
  upper := by
    intro s hs
    have d : 0 < (X.d:ℝ) := by exact_mod_cast h.2.2.1
    have high : (X.d:ℝ) * row b z X.v s ≤ (4:ℝ) * X.hi * X.v s := by
      exact_mod_cast (X.site h s hs).2.2
    rw [cast_row]
    field_simp
    linarith only [high]

theorem as_alpha (h : X.checks) : (X.cert h).A = (X.orig:ℝ)/X.least := by
  simp only [Cert.A,alpha,cert,h.2.2.2.2.2.1]

theorem as_beta (h : X.checks) : (X.cert h).B = (X.orig:ℝ)^2/X.norm := by
  simp only [Cert.B,beta,cert,cast_squares,h.2.2.2.2.2.1,h.2.2.2.2.2.2.1]

theorem half (h : X.checks) : 1/2 ≤ (X.cert h).u := by
  change 1/2 ≤ (X.hi:ℝ)/X.d
  have d : 0 < (X.d:ℝ) := by exact_mod_cast h.2.2.1
  have lo : (X.d:ℝ) ≤ 2 * X.hi := by exact_mod_cast h.2.2.2.2.1
  field_simp
  linarith only [lo]

end Entry
end RenewableSelfRevision.Certificates

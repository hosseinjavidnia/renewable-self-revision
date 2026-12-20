import RenewableSelfRevision.Recovery.Horizon
noncomputable section
namespace RenewableSelfRevision.Recovery
open Filter Set Topology Real RenewableSelfRevision.Learning RenewableSelfRevision.Formation
open scoped RealInnerProductSpace Classical

variable {i : Plant} {C p ε : ℝ}
open RenewableSelfRevision.Hardware RenewableSelfRevision.Hardware.Decision
namespace Horizon
variable {S A : Type*} [Fintype S] (D B : Decision S A) (c : S → ℝ)


/-- c is 1 on funded, covered starts. The unconditional upper estimate
charges every physical continuation including the obstruction class. -/
structure Bounds (i : Plant) (ε : ℝ) : Prop where
  tol : ε ∈ Ioc (0:ℝ) 0.0000001
  paid : ∀ s, c s ≤ 1
  funded : ∀ s, (rate i-2*ε)*c s ≤ close D B c s
  alive : ∀ s, close D B 1 s ≤ rate i+ε

theorem tube (h : Bounds D B c i ε) (j : ℕ) (s : S) :
    (rate i-2*ε)^j*c s ≤ run D B j s ∧ run D B j s ≤ (rate i+ε)^j*1 := by
  have hn : 0 ≤ rate i-2*ε := by linarith [(target i).1,h.tol.2]
  have hp : 0 ≤ rate i+ε := by linarith [(target i).1,h.tol.1]
  induction j generalizing s with
  | zero => simpa [run] using h.paid s
  | succ j ih =>
    rw [run,pow_succ,pow_succ,mul_assoc,mul_one]
    refine ⟨le_trans (mul_le_mul_of_nonneg_left (h.funded s) (pow_nonneg hn j)) ?_,
      le_trans ?_ (mul_le_mul_of_nonneg_left (h.alive s) (pow_nonneg hp j))⟩
    · exact B.scaled (fun y => D.scaled (fun x => (ih x).1))
    exact B.scaled' (fun y => D.scaled' (fun x => (ih x).2))

theorem gap {a b x y : ℝ} (hb : b ≤ 1)
    (hx : x < 1.0001*y) (hy : 0 < y)
    (hd : b+0.00022 < a) (hn : 0 ≤ b) :
    x*b < y*a := by
  have hh : 1.0001*b < a := by linarith
  exact (mul_le_mul_of_nonneg_right hx.le hn).trans_lt
    (by rw [mul_comm (1.0001:ℝ),mul_assoc];exact mul_lt_mul_of_pos_left hh hy)

theorem positive (s : S) (a : A) (v : S → ℝ) (hv : 0 ≤ v) : 0 ≤ D.leaf v s a :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (D.nn ..) (hv _)

theorem robust {N : ℕ} (h : Bounds D B c i ε) (he : small N ε)
    {j : ℕ} (hj : j ≤ N) (s : S) (a : A)
    (ha : D.leaf 1 s a ≤ 1) (hg : D.leaf 1 s a+0.00022 < D.truthful c s) :
    D.leaf (run D B j) s a < D.truthful (run D B j) s := by
  have hp := positive D s a _ zero_le_one
  have hh : 0 < rate i-2*ε := by linarith [(target i).1,h.tol.2]
  have hh' := gap ha (he i j hj) (pow_pos hh j) hg hp
  exact (D.scaled' (v:=1) (w:=run D B j) (fun x => (tube D B c h j x).2)).trans_lt
    (hh'.trans_le (D.scaled (fun x => (tube D B c h j x).1)))

theorem early {N : ℕ} (h : Bounds D B c i ε) (he : small N ε)
    {j : ℕ} (hj : j ≤ N) (s : S) (a : A)
    (ha : B.leaf (D.truthful 1) s a ≤ 1)
    (hg : B.leaf (D.truthful 1) s a+0.00022 < close D B c s) :
    B.leaf (D.truthful (run D B j)) s a < close D B (run D B j) s := by
  have hp := positive B s a _ (fun x => positive D x _ _ zero_le_one :
    0 ≤ D.truthful 1)
  have hh : 0 < rate i-2*ε := by linarith [(target i).1,h.tol.2]
  have hu := gap ha (he i j hj) (pow_pos hh j) hg hp
  refine lt_of_le_of_lt ?_ (hu.trans_le ?_)
  · exact B.scaled' fun _ => D.scaled' fun x => (tube D B c h j x).2
  exact B.scaled fun _ => D.scaled fun x => (tube D B c h j x).1

end Horizon
end RenewableSelfRevision.Recovery

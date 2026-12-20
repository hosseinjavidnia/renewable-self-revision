import RenewableSelfRevision.PeriodAudit.Season
noncomputable section
namespace RenewableSelfRevision.PeriodAudit
open HistoricalFormation.Floquet Real Filter Topology Matrix Set
open scoped Matrix.Norms.Operator

def sep (U : M) := √((U 0 0-U 1 1)^2+4*(U 0 1*U 1 0))
def large (U : M) := (U 0 0+U 1 1+sep U)/2
def small (U : M) := (U 0 0+U 1 1-sep U)/2
variable {U : M} {x : V} {r t : ℝ}

theorem roots (h : strict U) : 0 < small U ∧ small U < large U ∧
    large U + small U = U 0 0 + U 1 1 ∧ large U * small U = U 0 0*U 1 1-U 0 1*U 1 0 := by
  have ht := h.2
  rw [det_fin_two] at ht
  have hs : 0 < (U 0 0-U 1 1)^2+4*(U 0 1*U 1 0) :=
    add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos (by norm_num) (mul_pos (h.1 _ _) (h.1 _ _)))
  have hp := sqrt_pos.2 hs
  have he := sq_sqrt hs.le
  unfold small large sep
  refine ⟨?_,by linarith,by ring,by linarith⟩
  have hm := add_pos (h.1 0 0) (h.1 1 1)
  have hu : √((U 0 0-U 1 1)^2+4*(U 0 1*U 1 0)) < U 0 0+U 1 1 := by
    nlinarith
  linarith

theorem identify (he : r+t=U.trace) (hp : r*t=U.det) (ho : t ≤ r) :
    large U = r ∧ small U = t := by
  simp [trace,diag,Fin.sum_univ_two,det_fin_two] at he hp
  have hd : sep U = r-t := by
    unfold sep
    rw [show (U 0 0-U 1 1)^2+4*(U 0 1*U 1 0) = (r-t)^2 by
      linarith [congrArg (fun z => z^2) he],sqrt_sq (sub_nonneg.mpr ho)]
  unfold large small
  rw [hd]; constructor <;> linarith

def base (x : V) := 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ 0 < x 0+x 1
theorem base.nonneg (h : base x) (i : Fin 2) : 0 ≤ x i := by
  rcases show i = 0 ∨ i = 1 by omega with rfl|rfl
  · exact h.1
  exact h.2.1

def head (U : M) (x : V) : V :=
  fun i => ((U *ᵥ x) i - small U*x i)/(large U-small U)
def tail (U : M) (x : V) := x-head U x

theorem head_pos (h : strict U) (hu : base x) (i : Fin 2) : 0 < head U x i := by
  obtain ⟨_,hs,he,hp⟩ := roots h
  rcases show i = 0 ∨ i = 1 by omega with rfl|rfl
  · simp only [head,mulVec,dotProduct,Fin.sum_univ_two]
    exact leading (h.1 0 1) (h.1 1 0) hs he hp hu.1 hu.2.1 hu.2.2
  simp only [head,mulVec,dotProduct,Fin.sum_univ_two]
  rw [add_comm (U 1 0*x 0)]
  exact leading (d:=U 0 0) (h.1 1 0) (h.1 0 1) hs (by linarith) (by linarith) hu.2.1 hu.1
    (by linarith [hu.2.2])

theorem split (h : strict U) (x : V) (n : ℕ) :
    U^n *ᵥ x = large U^n • head U x + small U^n • tail U x := by
  let v (k : ℕ) := U^k *ᵥ x
  have ha (k : ℕ) : v (k+1) 0 = U 0 0 * v k 0 + U 0 1 * v k 1 := by
    change (U^(k+1) *ᵥ x) 0 = _
    rw [pow_succ',←mulVec_mulVec]
    change (U *ᵥ v k) 0 = _
    rw [mulVec,dotProduct,Fin.sum_univ_two]
  have hb (k : ℕ) : v (k+1) 1 = U 1 1 * v k 1 + U 1 0 * v k 0 := by
    change (U^(k+1) *ᵥ x) 1 = _
    rw [pow_succ',←mulVec_mulVec]
    change (U *ᵥ v k) 1 = _
    rw [mulVec,dotProduct,Fin.sum_univ_two,add_comm]
  obtain ⟨_,hs,he,hp⟩ := roots h
  ext i
  rcases show i = 0 ∨ i = 1 by omega with rfl|rfl
  · simpa only [v,pow_one,pow_zero,one_mulVec,Pi.add_apply,Pi.smul_apply,smul_eq_mul,head,tail,
      Pi.sub_apply] using decomposition (x:=fun k => v k 0) (y:=fun k => v k 1) hs he hp ha
        (fun j => (hb j).trans (add_comm _ _)) n
  simpa only [v,pow_one,pow_zero,one_mulVec,Pi.add_apply,Pi.smul_apply,smul_eq_mul,head,tail,
      Pi.sub_apply] using decomposition (a:=U 1 1) (b:=U 1 0) (c:=U 0 1) (d:=U 0 0)
        (x:=fun k => v k 1) (y:=fun k => v k 0) hs (by linarith) (by linarith) hb
        (fun j => (ha j).trans (add_comm _ _)) n

end RenewableSelfRevision.PeriodAudit

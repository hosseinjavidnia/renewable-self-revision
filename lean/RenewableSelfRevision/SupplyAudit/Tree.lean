import RenewableSelfRevision.Supply.Posterior
import RenewableSelfRevision.Supply.Menu

/-! Each level enumerates the distinct surviving positive histories.
There may be unlisted losses, arbitrary splitting of a word across
subsequent histories, and a different action lottery at every prefix. -/
noncomputable section
namespace RenewableSelfRevision.Supply.Tree
open Finset Real Entry Entry.Graph
open scoped Classical
variable {I E U W : Type} [Fintype I] [Fintype E] [Fintype U] [Fintype W]

def group (p : W → ℝ) (parent : W → U) (label : W → E) (i : U) (e : E) :=
  ∑ w, if parent w = i ∧ label w = e then p w else 0

theorem gather (p : W → ℝ) (parent : W → U) (label : W → E) (v : U → E → ℝ) :
    ∑ i, ∑ e, group p parent label i e * v i e = ∑ w, p w * v (parent w) (label w) := by
  simpa [group,Fintype.sum_prod_type,Prod.mk.injEq] using
    (collect p (fun w => (parent w,label w)) (fun k => v k.1 k.2))

inductive Paid (H : Graph I E) :
    ℕ → (W : Type) → [Fintype W] → (W → ℝ) → (W → E → ℕ) → Prop
  | start {W : Type} [Fintype W] {p : W → ℝ} (pos : ∀ w, 0 < p w)
      (mass : ∑ w, p w ≤ 1) :
      Paid H 0 W p 0
  | step {n : ℕ} {U W : Type} [Fintype U] [Fintype W]
      {p : U → ℝ} {N : U → E → ℕ} (prev : Paid H n U p N)
      (parent : W → U) (label : W → E) (α : U → I → ℝ)
      (nn : ∀ i j, 0 ≤ α i j) (sub : ∀ i, ∑ j, α i j ≤ 1)
      {r : W → ℝ} (pos : ∀ w, 0 < r w)
      (charge : ∀ i e, group r parent label i e ≤ p i * α i (H.src e) * H.p e) :
      Paid H (n+1) W r (fun w e => N (parent w) e + if label w = e then 1 else 0)

variable {H : Graph I E} {p : W → ℝ} {N : W → E → ℕ} {n : ℕ}

omit [Fintype E] in
theorem Paid.pos (h : Paid H n W p N) (w : W) : 0 < p w := by
  cases h with
  | start pos => exact pos w
  | step _ _ _ _ _ _ pos => exact pos w

theorem Paid.length (h : Paid H n W p N) (w : W) : ∑ e, N w e = n := by
  induction h with
  | start => simp
  | step _ par lab _ _ _ _ _ ih => simp [sum_add_distrib,ih]

theorem Paid.budget (h : Paid H n W p N) (q : E → ℝ)
    (hq : ∀ e, 0 ≤ q e) (hr : ∀ i, H.out q i ≤ 1) :
    ∑ w, p w * ∏ e, (q e / H.p e)^(N w e) ≤ 1 := by
  let z := fun e => q e / H.p e
  have hz (e : E) : 0 ≤ z e := div_nonneg (hq e) (H.pos e).le
  induction h with
  | start hp hm => simpa
  | @step n U W _ _ p N prev par lab α hα hs r _ hc ih =>
    let v := fun i => ∏ e, z e ^ (N i e)
    have hv (i : U) : 0 ≤ v i := prod_nonneg fun e _ => pow_nonneg (hz e) _
    have he (w : W) :
        ∏ e, (q e / H.p e) ^ (N (par w) e + if lab w = e then 1 else 0) =
          v (par w) * z (lab w) := by
      simp only [pow_add,prod_mul_distrib]
      simp [v,z]
    simp_rw [he]
    rw [←gather r par lab (fun i e => v i * z e)]
    refine le_trans (sum_le_sum fun i _ => ?_) ih
    have hu : ∑ e, α i (H.src e) * q e ≤ 1 := by
      rw [scale_rows H]
      exact (sum_le_sum (fun j _ => mul_le_of_le_one_right (hα i j) (hr j))).trans (hs i)
    refine le_trans ?_ (mul_le_of_le_one_right (mul_nonneg (prev.pos i).le (hv i)) hu)
    rw [mul_sum]
    refine sum_le_sum fun e _ =>
      (mul_le_mul_of_nonneg_right (hc i e) (mul_nonneg (hv i) (hz e))).trans_eq ?_
    have ht := H.pos e
    dsimp [v,z]
    field_simp

end RenewableSelfRevision.Supply.Tree

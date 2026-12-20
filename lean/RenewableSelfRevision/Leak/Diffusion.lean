import RenewableSelfRevision.Nonlinear.Minimum
import RenewableSelfRevision.RobinPass.Scalar

/-! The standard scalar Brownian driver from the fair walk, used as
both the physical driving increment and the change mark. -/
noncomputable section
namespace RenewableSelfRevision.Leak
open Wiener Nonlinear RobinPass Set Filter Topology
open scoped NNReal Classical

def drain (ℓ : ℝ) (x : Unit → ℝ) (i : Unit) := ℓ*(1-x i)
def box (a : ℝ) := Icc (0:Unit → ℝ) (fun _ => a)
def P (ℓ a z : ℝ) := pressure L X (drain ℓ) (box a) (price z)
def shifted (ℓ a δ z : ℝ) := P ℓ a z + z*δ
def optimum (ℓ a δ : ℝ) := ⨅ z : Ici (0:ℝ), shifted ℓ a δ z.val

variable {ℓ a δ : ℝ}

theorem rank : Function.Surjective (X.comp L) := by
  intro m
  refine ⟨(fun i => (price (m ())) (L (Pi.single i (1:ℝ)))),?_⟩
  have he := standard_drift (m ())
  rw [drift] at he
  refine show X (L (fun i => (price (m ())) (L (Pi.single i (1:ℝ))))) = m from ?_
  rw [he]
  ext i
  rfl

theorem domain (ha : 0 < a) : Domain (box a) :=
  ⟨isCompact_Icc,fun _ hg _ hh he => ⟨hh,he.trans hg.2⟩,a,ha,fun _ => ha.le,le_rfl⟩

theorem drain_lip (hl : 0 ≤ ℓ) : LipschitzWith ⟨ℓ,hl⟩ (drain ℓ) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  refine (dist_pi_le_iff (by positivity)).mpr fun i => ?_
  rw [drain,drain,← smul_eq_mul,← smul_eq_mul,dist_smul₀,dist_sub_left,Real.norm_of_nonneg hl]
  exact mul_le_mul_of_nonneg_left (dist_le_pi_dist _ _ _) hl

theorem drain_cooperative (ℓ : ℝ) : Cooperative (drain ℓ) := by
  intro x y _ _ i h
  simp [drain,h]

theorem drain_ordered (hl : 0 ≤ ℓ) : Ordered (drain ℓ) :=
  ordered (drain_lip hl) (drain_cooperative ℓ)

theorem drain_nonexpansive (hl : 0 ≤ ℓ) : Nonlinear.Nonexpansive (drain ℓ) := by
  refine nonexpansive (drain_lip hl) (drain_cooperative ℓ) ?_
  intro x _ c hc i
  exact mul_le_mul_of_nonneg_left (by dsimp; linarith) hl

theorem pressure_def (hl : 0 ≤ ℓ) (ha : 0 < a) (z : ℝ) :
    P ℓ a z = z^2/2 - loss (X.comp L) (plus (drain ℓ) (X z)) (box a) := by
  rw [P,pressure_identity L X rank (drain_lip hl) (drain_ordered hl) (domain ha),
    standard_price,standard_drift]

theorem negative (hl : 0 ≤ ℓ) (ha : 0 < a) (δ : ℝ) : shifted ℓ a δ 0 < 0 := by
  rw [shifted,P,price,zero_smul,zero_mul,add_zero]
  exact zero_negative L X rank (drain_lip hl) (drain_ordered hl) (domain ha) ()

theorem shifted_continuous (hl : 0 ≤ ℓ) (ha : 0 < a) (δ : ℝ) : Continuous (shifted ℓ a δ) := by
  exact ((pressure_continuous (domain ha) L X rank (drain_lip hl) (drain_ordered hl)).comp
    (continuous_id.smul continuous_const)).add (continuous_id.mul continuous_const)

theorem box_scale (a : ℝ) {r : ℝ} (hr : 0 < r) : Upper.dilate r (box a) = box (r*a) := by
  ext x
  simp only [Upper.dilate,box,mem_setOf,mem_Icc,Pi.le_def,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,
    inv_mul_le_iff₀ hr,le_inv_mul_iff₀ hr,mul_zero]

end RenewableSelfRevision.Leak

import RenewableSelfRevision.Latches.Robust
import Mathlib.Analysis.Normed.Lp.lpSpace
noncomputable section
namespace RenewableSelfRevision.Latches
open Filter Set Topology RenewableSelfRevision.Learning
open NormedSpace
open scoped ENNReal Classical
namespace Families
variable {I : Type*} (A : I → Type*) [∀ i, NormedRing (A i)] [∀ i, NormedAlgebra ℝ (A i)]
    [∀ i, NormOneClass (A i)] [∀ i, CompleteSpace (A i)]


def atRing (i : I) : lp A ∞ →+* A i where
  toFun x := x i
  map_zero' := rfl
  map_add' _ _ := rfl
  map_one' := rfl
  map_mul' _ _ := rfl

def atLinear (i : I) : lp A ∞ →L[ℝ] A i :=
  LinearMap.mkContinuous
    ({toFun := fun x => x i, map_add' := by intros; rfl,
      map_smul' := by intros; rfl} : lp A ∞ →ₗ[ℝ] A i) 1
    (by intro x;rw [one_mul]; exact lp.norm_apply_le_norm ENNReal.top_ne_zero x i)

omit [∀ (i : I), CompleteSpace (A i)] in
theorem at_norm (i : I) : ‖atLinear A i‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
    rw [one_mul]; exact lp.norm_apply_le_norm ENNReal.top_ne_zero x i

theorem at_exp (i : I) (x : lp A ∞) :
    atLinear A i (exp ℝ x) = exp ℝ (atLinear A i x) :=
  map_exp ℝ (atRing A i) (atLinear A i).continuous x

def embed (i : I) (x : A i) : lp A ∞ := lp.single ∞ i x

omit [∀ (i : I), CompleteSpace (A i)] [∀ i, NormOneClass (A i)] [(i : I) → NormedAlgebra ℝ (A i)] in
theorem embed_norm (i : I) (x : A i) : ‖embed A i x‖ = ‖x‖ :=
  lp.norm_single (by simp) i x

omit [∀ (i : I), CompleteSpace (A i)] in
theorem point (i : I) (x : A i) : atLinear A i (embed A i x) = x :=
  lp.single_apply_self ∞ i x

theorem value (i : I) (L : A i →L[ℝ] ℝ) (Q R : A i) (t h : ℝ) :
    response (L.comp (atLinear A i)) (embed A i Q+h • embed A i R) t =
    response L (Q+h • R) t := by
  rw [response,response,ContinuousLinearMap.comp_apply,at_exp,map_smul,map_add,
    map_smul,point,point]

omit [∀ (i : I), CompleteSpace (A i)] in
theorem linear_bound (i : I) (L : A i →L[ℝ] ℝ) :
    ‖L.comp (atLinear A i)‖ ≤ ‖L‖ :=
  (L.opNorm_comp_le _).trans (mul_le_of_le_one_right (norm_nonneg _) (at_norm A i))

theorem dimension {M : ℝ} (hM : 0 < M) :
    ∃ C > (0:ℝ), ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ (i : I) (L : A i →L[ℝ] ℝ) (Q R : A i),
      ‖L‖ ≤ M → ‖Q‖ ≤ M → ‖R‖ ≤ M →
        |response L Q t - L 1 - t*L Q| ≤ C*t^2 ∧
        |responseSlope L Q R t - t*L R| ≤ C*t^2 := by
  obtain ⟨C,hC,h⟩ := uniform (lp A ∞) hM
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with t ht
  intro i L Q R hL hQ hR
  have ha := ht _ _ _ ((linear_bound A i L).trans hL)
    ((embed_norm A i Q).trans_le hQ) ((embed_norm A i R).trans_le hR)
  have he := value A i L Q R t 0
  rw [zero_smul,add_zero,zero_smul,add_zero] at he
  have hs : responseSlope (L.comp (atLinear A i)) (embed A i Q) (embed A i R) t =
      responseSlope L Q R t := by unfold responseSlope; simp_rw [value]
  rwa [he,hs,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply,point,point,show atLinear A i 1 = 1 from rfl] at ha

end Families

theorem varying {I : Type*} (S : I → Type*) [∀ i, Fintype (S i)] [∀ i, Nonempty (S i)]
    {M : ℝ} (hM : 0 < M) :
    ∃ C > (0:ℝ), ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ (i : I) {p : Rates} {α β : ℝ}
      (D : TwoDamage (S i) p α β), fits D M →
      rows p α β C t (fun j => baseline D j t) (fun j => physicalRow D j t) := by
  obtain ⟨C,hC,h⟩ := Families.dimension (fun i => Gen (S i)) hM
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with t ht
  intro i p α β D hd j
  have ha := ht i (readMargin D j) D.Q D.R
    ((read_bound D j).trans (hd.2.2 j)) hd.1 hd.2.1
  rwa [initial_generator,initial_direction,initial_eval,mul_neg,sub_neg_eq_add] at ha

end RenewableSelfRevision.Latches

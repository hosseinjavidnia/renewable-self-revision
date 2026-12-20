import RenewableSelfRevision.NonlinearBlock.ScalarLower
import RenewableSelfRevision.Leak.Divergence
import RenewableSelfRevision.Airy.Formula
import RenewableSelfRevision.Airy.Decimal

/-! The two time limits use the original frequency window. A dummy
tolerance in the generic squeeze lemma leaves each event unchanged. -/
noncomputable section
namespace RenewableSelfRevision.NonlinearBlock.Scalar
open Markov RobinPass Wiener Nonlinear Leak Set Filter Topology MeasureTheory
open scoped NNReal Classical
variable {ℓ a δ B u r T d : ℝ}

theorem finite_and_limit {F : ℝ → Unit → List Bool → Prop} {p : ℝ}
    (h : Upper.Bounds Q.weightPath (fun B _ => F B) 0 p)
    (sup inf : ℝ → EReal)
    (hs : ∀ B, Upper.timeSup Q.weightPath (fun B _ => F B) () B 1 = sup B)
    (hi : ∀ B, Upper.timeInf Q.weightPath (fun B _ => F B) () B 1 = inf B) :
    (∀ᶠ B in atTop, Upper.finiteRate (sup B) ∧ Upper.finiteRate (inf B)) ∧
    Tendsto (fun B => -(B^2)*(sup B).toReal) atTop (𝓝 (-p)) ∧
    Tendsto (fun B => -(B^2)*(inf B).toReal) atTop (𝓝 (-p)) := by
  have he (B : ℝ) : Upper.gammaSup Q.weightPath (fun B _ => F B) () B = sup B := by
    refine Eq.trans ?_ (hs B)
    exact le_antisymm (sInf_le ⟨(1:ℝ),mem_Ioi.mpr (zero_lt_one : (0:ℝ) < 1),rfl⟩) (le_sInf (by rintro _ ⟨_,_,rfl⟩; exact le_rfl))
  have he' (B : ℝ) : Upper.gammaInf Q.weightPath (fun B _ => F B) () B = inf B := by
    refine Eq.trans ?_ (hi B)
    exact le_antisymm (sInf_le ⟨(1:ℝ),mem_Ioi.mpr (zero_lt_one : (0:ℝ) < 1),rfl⟩) (le_sInf (by rintro _ ⟨_,_,rfl⟩; exact le_rfl))
  refine ⟨?_,?_⟩
  · filter_upwards [h.finite] with B hB
    rw [← he,← he']
    exact hB ()
  simpa only [he,he',zero_sub,mul_neg,neg_mul] using h.capacity (fun _ => ())

theorem law (hl : 0 < ℓ) (ha : 0 < a) (ha' : a ≤ 1) (hd : ℓ*(1-a) < δ) :
    0 < -optimum ℓ a δ ∧
    IsGreatest ((fun z => -P ℓ a z-z*δ) '' Ici 0) (-optimum ℓ a δ) ∧
    (∀ᶠ B in atTop, Upper.finiteRate (gammaSup ℓ a B δ) ∧ Upper.finiteRate (gammaInf ℓ a B δ)) ∧
    Tendsto (fun B => -(B^2)*(gammaSup ℓ a B δ).toReal) atTop (𝓝 (-optimum ℓ a δ)) ∧
    Tendsto (fun B => -(B^2)*(gammaInf ℓ a B δ).toReal) atTop (𝓝 (-optimum ℓ a δ)) := by
  have h : Upper.Bounds Q.weightPath (fixed ℓ a δ) 0 (optimum ℓ a δ) :=
    ⟨Q.weightPath_nn,fun _ _ _ _ _ _ _ h => h,fun _ => upper hl ha ha' hd,fun _ => lower hl ha ha' hd⟩
  refine ⟨neg_pos.mpr (optimum_negative hl ha hd),?_,
    finite_and_limit (F:=fun B => test ℓ a B δ) h _ _ (fun _ => rfl) (fun _ => rfl)⟩
  obtain ⟨⟨z,hz,hz'⟩,hm⟩ := Leak.minimum hl ha hd
  refine ⟨⟨z,hz,?_⟩,?_⟩
  · rw [← hz',shifted,neg_add,← sub_eq_add_neg]
  rintro _ ⟨y,hy,rfl⟩
  have hv := neg_le_neg (hm y hy)
  rwa [shifted,neg_add,← sub_eq_add_neg] at hv

theorem boundary (hl : 0 < ℓ) {α : ℝ} (hα : 0 < α) (hα' : α < 1) :
    (∀ᶠ B in atTop, ∀ δ ≤ ℓ*α,
      gammaSup ℓ (1-α) B δ = ⊥ ∧ gammaInf ℓ (1-α) B δ = ⊥) ∧
    Tendsto (fun δ => -optimum ℓ (1-α) δ) (𝓝[>] (ℓ*α)) atTop ∧
    Tendsto (fun δ => (δ-ℓ*α)^2 * (-optimum ℓ (1-α) δ))
      (𝓝[>] (ℓ*α)) (𝓝 (2*Airy.a₁^3/27*ℓ^2)) := by
  refine ⟨?_,?_,Airy.airy hl hα hα'⟩
  · simpa only [sub_sub_cancel] using threshold_excluded hl (sub_pos.mpr hα') (by linarith)
  · simpa only [sub_sub_cancel] using divergence hl (sub_pos.mpr hα')

end RenewableSelfRevision.NonlinearBlock.Scalar

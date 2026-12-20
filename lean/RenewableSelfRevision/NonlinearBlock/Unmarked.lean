import RenewableSelfRevision.NonlinearBlock.ScalarLaw

/-! Running with the guard alone. In particular this experiment has finite
cost in the same model where an arbitrarily tight change target can fail. -/
noncomputable section
namespace RenewableSelfRevision.NonlinearBlock.Scalar
open Markov RobinPass Wiener Nonlinear Leak Set Filter Topology MeasureTheory
open scoped NNReal Classical
variable {ℓ a δ B u r T d : ℝ}

abbrev V := EuclideanSpace ℝ Empty
def quiet (ℓ a B : ℝ) (_ : Unit) := Safe ℓ a B 0
def guardSup (ℓ a B : ℝ) := Upper.timeSup Q.weightPath (fun B _ => quiet ℓ a B) () B 1
def guardInf (ℓ a B : ℝ) := Upper.timeInf Q.weightPath (fun B _ => quiet ℓ a B) () B 1

theorem unmarked (hl : 0 < ℓ) (ha : 0 < a) (ha' : a ≤ 1) :
    0 < -P ℓ a 0 ∧
    (∀ᶠ B in atTop, Upper.finiteRate (guardSup ℓ a B) ∧ Upper.finiteRate (guardInf ℓ a B)) ∧
    Tendsto (fun B => -(B^2)*(guardSup ℓ a B).toReal) atTop (𝓝 (-P ℓ a 0)) ∧
    Tendsto (fun B => -(B^2)*(guardInf ℓ a B).toReal) atTop (𝓝 (-P ℓ a 0)) := by
  let F := fun B (_ : ℝ) => quiet ℓ a B
  have hn : ∀ x ∈ box a, 0 ≤ x := fun _ h => h.1
  have hs : Function.Surjective (X.comp (Lower.lawMap Q () Y)) := by rw [driver]; exact Leak.rank
  have h : Upper.Bounds Q.weightPath F 0 (P ℓ a 0) := by
    refine ⟨Q.weightPath_nn,fun _ _ _ _ _ _ _ h => h,fun r h => ?_,fun r h => ?_⟩
    · have hp : pressure (Lower.lawMap Q () Y) X (drain ℓ) (box a) 0 < r := by
        simpa [driver,P,price] using h
      have hf : Upper.Factor Q Q.weightPath F 0 0 0 :=
        fun _ _ _ _ _ _ _ => by simp
      have hc : Upper.Current Q Y 0 F 0 := fun _ _ _ _ _ _ _ _ => by simp
      apply NonlinearBlock.upper Q () Y X (book ℓ) (drain_lip hl.le) (drain_ordered hl.le)
        (Leak.domain ha) hn (tracks_direct Q () Y X) centered' hs _ (tendsto_const_nhds (x:=(0:ℝ)))
        hf hc _ hp
      refine Eventually.of_forall fun B _ _ _ w _ h => ⟨0,le_rfl,?_⟩
      exact fun y hy => ⟨y,(safe ℓ B a 0 le_rfl w).mpr h hy,(dist_self _).le⟩
    · let Z : ℝ →L[ℝ] V := 0
      have hj : Function.Surjective (fun u =>
          (X (Lower.lawMap Q () Y u),Z (Lower.lawMap Q () Y u))) := by
        rintro ⟨x,v⟩
        obtain ⟨u,hu⟩ := hs x
        exact ⟨u,Prod.ext hu (Subsingleton.elim _ _)⟩
      let S : Empty → Unit → Bool → List ℝ := Empty.elim
      have hf : Lower.normalization Q Q.weightPath F 0 0 0 :=
        fun _ _ _ _ _ _ _ => by simp
      refine NonlinearBlock.lower Q () Y X Z (drain_lip hl.le) (drain_ordered hl.le)
        (drain_nonexpansive hl.le) (guard ha ha') (book ℓ) S hj (tracks_direct Q () Y X)
        centered' (fun j => j.elim) hf ?_ ?_
      · intro d hd
        refine Eventually.of_forall fun B _ _ _ w _ _ _ hv => (safe ℓ B a 0 le_rfl w).mp ?_
        intro y hy
        exact (Leak.domain ha).down _ (hv y hy) y (visits_nn Q _ B () le_rfl w y hy)
          (fun _ => le_add_of_nonneg_right hd.le)
      · have he (v : V) : Coefficient.priceMap Z v = 0 := by
          rw [Subsingleton.elim v 0,map_zero]
        simpa only [minRate,driver,he,ciInf_const,P,price,zero_smul] using h
  have hp := Leak.negative hl.le ha 0
  refine ⟨neg_pos.mpr (by simpa [shifted] using hp),?_⟩
  exact finite_and_limit (F:=quiet ℓ a) h _ _ (fun _ => rfl) (fun _ => rfl)

end RenewableSelfRevision.NonlinearBlock.Scalar

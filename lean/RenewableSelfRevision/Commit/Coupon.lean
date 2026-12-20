import RenewableSelfRevision.Commit.Semigroup
noncomputable section
namespace RenewableSelfRevision.Commit
open Filter Set Topology RenewableSelfRevision.Learning
open scoped RealInnerProductSpace Classical

open RenewableSelfRevision.Latches RenewableSelfRevision.Predictor NormedSpace
variable {S : Type*} [Fintype S] {D : Gen S}

variable (B : Tank)
theorem conserves (r k h d g : ℝ) : B.dynamics r k h d g 1 = 0 := by
  ext i
  rcases i with _|⟨l,u,w⟩
  · rfl
  change B.row r k h d g (some (l,u,w)) 1 = 0
  simp only [Tank.row]
  split_ifs <;>simp [Tank.jump]

theorem inward {r k h d g : ℝ} (hr : 0 ≤ r) (hk : 0 ≤ k) (hh : 0 ≤ h)
    (hd : 0 ≤ d) (hg : 0 ≤ g) (f : B.State → ℝ) (hf : 0 ≤ f) :
    0 ≤ (B.dynamics r k h d g + (r+k+(d+h+h)+g) • (1:Gen B.State)) f := by
  rintro (_|⟨l,u,w⟩)
  · change (0:ℝ) ≤ 0+(r+k+(d+h+h)+g)*f none
    rw [zero_add]
    exact mul_nonneg (by positivity) (hf none)
  let x := some (l,u,w)
  have pay (y : B.State) (a : ℝ) (ha : 0 ≤ a) :
      -a*f x ≤ (a • B.jump x y) f := by
    change -a*f x ≤ a*(f y-f x)
    linarith [mul_nonneg ha (show 0 ≤ f y from hf y)]
  have cond (y : B.State) (a : ℝ) (ha : 0 ≤ a) (P : Prop) [Decidable P] :
      -a*f x ≤ (if P then a • B.jump x y else 0) f := by
    split
    · exact pay y a ha
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) (hf x)
  let z := d+(if l then h else 0)+(if u then h else 0)
  have hz : 0 ≤ z := by unfold z;split_ifs <;> positivity
  have hw : z ≤ d+h+h := by unfold z;split_ifs <;>linarith
  change (0:ℝ) ≤ B.row r k h d g x f + (r+k+(d+h+h)+g)*f x
  simp only [x,Tank.row,ContinuousLinearMap.add_apply]
  apply neg_le_iff_add_nonneg.mp
  apply le_trans _ (add_le_add (add_le_add (add_le_add (cond _ r hr _) (cond _ k hk _))
    (pay _ z hz)) (cond _ g hg _))
  change -((r+k+(d+h+h)+g)*f x) ≤ _
  linarith [mul_le_mul_of_nonneg_right hw (show 0 ≤ f x from hf x)]

theorem observation {r k h d g t : ℝ} (hr : 0 ≤ r) (hk : 0 ≤ k) (hh : 0 ≤ h)
    (hd : 0 ≤ d) (hg : 0 ≤ g) (ht : 0 ≤ t) (α β : ℝ) (i : Fin 4) :
    let T := exp ℝ (t • B.dynamics r k h d g)
    Law (kernel T B.startState) ∧
    (∀ x, |B.values i x| ≤ 1) ∧
    expectation (kernel T B.startState) (B.values i) =
      baseline (B.model r k h d g α β) i t := by
  intro T
  exact ⟨law (inward B hr hk hh hd hg) (conserves B _ _ _ _ _) ht _,
    fun x => (Real.norm_eq_abs _).symm.trans_le ((norm_le_pi_norm _ x).trans
      (B.readAtMost i)),averaging T _ _⟩

end RenewableSelfRevision.Commit

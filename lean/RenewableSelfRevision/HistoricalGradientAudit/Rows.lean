import RenewableSelfRevision.HistoricalGradientAudit.Paired
import RenewableSelfRevision.HistoricalGradientAudit.Cutoff

noncomputable section
namespace RenewableSelfRevision.HistoricalGradientAudit
open Module Real Finset
open scoped RealInnerProductSpace
abbrev V (I : Type*) := EuclideanSpace ℝ I
variable {I D : Type*} [Fintype I] [Fintype D]
    {J K : V D →L[ℝ] V I} {ε : ℝ}

theorem coord (x : V I) (i : I) : |x i| ≤ ‖x‖ := by
  simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x i

theorem decompose [DecidableEq D] (x : V D) : x = ∑ j, x j • EuclideanSpace.single j (1:ℝ) := by
  apply PiLp.ext
  intro i
  change x i = (EuclideanSpace.proj i : V D →L[ℝ] ℝ) (∑ j, x j • EuclideanSpace.single j (1:ℝ))
  rw [map_sum]
  simp [EuclideanSpace.single_apply]

def col [DecidableEq D] (J : V D →L[ℝ] V I) (ij : I × D) : ℝ :=
  J (EuclideanSpace.single ij.2 1) ij.1

def row [DecidableEq I] (J : V D →L[ℝ] V I) (i : I) : V D :=
  J.toLinearMap.adjoint (EuclideanSpace.single i 1)

theorem rowAction [DecidableEq I] (J : V D →L[ℝ] V I) (i : I) (x : V D) :
    ⟪row J i,x⟫ = J x i := by
  rw [row,LinearMap.adjoint_inner_left,EuclideanSpace.inner_single_left,map_one,one_mul]
  rfl

theorem rowCol [DecidableEq I] [DecidableEq D] (J : V D →L[ℝ] V I) (i : I) (j : D) :
    row J i j = col J (i,j) := by
  unfold col
  rw [← rowAction,EuclideanSpace.inner_single_right,one_mul]
  rfl

theorem colApply [DecidableEq D] (J : V D →L[ℝ] V I) (i : I) (x : V D) :
    J x i = ∑ j, col J (i,j)*x j := by
  change (EuclideanSpace.proj i : V I →L[ℝ] ℝ) (J x) = _
  conv_lhs => rw [decompose x]
  rw [map_sum,map_sum]
  apply sum_congr rfl
  intro j _
  rw [map_smul,map_smul,smul_eq_mul,mul_comm]
  rfl

theorem rowRadius [DecidableEq I] [DecidableEq D] (he : 0 ≤ ε)
    (h : ∀ p : I × D, |col J p - col K p| ≤ ε) (i : I) :
    ‖row J i - row K i‖ ≤ √(Fintype.card D:ℝ)*ε := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [EuclideanSpace.norm_sq_eq,mul_pow,Real.sq_sqrt (by positivity)]
  have heq : ∑ _j : D, ε^2 = (Fintype.card D:ℝ)*ε^2 := by simp
  rw [← heq]
  apply sum_le_sum
  intro j _
  rw [PiLp.sub_apply,Real.norm_eq_abs,rowCol,rowCol]
  exact pow_le_pow_left₀ (abs_nonneg _) (h (i,j)) _

theorem operatorRadius [DecidableEq D] (he : 0 ≤ ε)
    (h : ∀ p : I × D, |col J p - col K p| ≤ ε) :
    ‖J-K‖ ≤ √((Fintype.card I:ℝ)*Fintype.card D)*ε := by
  apply HistoricalFormation.entries he (fun i j => col (J-K) (i,j)) (J-K) (fun x i => colApply _ i x)
  exact fun i j => h (i,j)

theorem rowNorm (he : ‖J-K‖ ≤ ε) (i : I) :
    ‖(EuclideanSpace.proj i).comp J - (EuclideanSpace.proj i).comp K‖ ≤ ε := by
  refine ((EuclideanSpace.proj i).comp J - (EuclideanSpace.proj i).comp K).opNorm_le_bound ((norm_nonneg _).trans he) ?_
  intro x
  have hh := (coord ((J-K) x) i).trans ((J-K).le_of_opNorm_le he x)
  rw [Real.norm_eq_abs]
  exact hh

theorem forceError [DecidableEq I] (he : ‖J-K‖ ≤ ε) (i : I) :
    ‖row J i - row K i‖ ≤ ε := by
  let a := row J i - row K i
  by_cases hz : a = 0
  · change ‖a‖ ≤ ε
    rw [hz,norm_zero]
    exact (norm_nonneg _).trans he
  have hh := (coord ((J-K) a) i).trans ((J-K).le_of_opNorm_le he a)
  have hi : ((J-K) a) i = ‖a‖^2 := by
    rw [← real_inner_self_eq_norm_sq]
    change J a i - K a i = ⟪row J i - row K i,a⟫
    rw [inner_sub_left,rowAction,rowAction]
  rw [hi,abs_of_nonneg (sq_nonneg _),pow_two] at hh
  exact le_of_mul_le_mul_right hh (norm_pos_iff.mpr hz)

theorem strictMinimum [Nonempty I] {f g : I → ℝ} {a : ℝ}
    (h : ∀ i, a ≤ g i - f i) (ha : 0 < a) :
    univ.inf' univ_nonempty f < univ.inf' univ_nonempty g := by
  have hk : univ.inf' univ_nonempty f + a ≤ univ.inf' univ_nonempty g := by
    apply Finset.le_inf'
    intro i hi
    linarith [inf'_le f hi,h i]
  exact (lt_add_of_pos_right _ ha).trans_le hk

theorem coneMinimum [Nonempty I] {f : I → V D → ℝ} {x u : V D}
    {A : I → ℝ → V D →L[ℝ] ℝ} {r γ L : ℝ}
    (hd : ∀ i, ∀ t ∈ Set.Icc (0:ℝ) 1, HasFDerivAt (f i) (A i t) (x+t • u))
    (hl : ∀ i, ∀ t ∈ Set.Icc (0:ℝ) 1, ‖A i t-A i 0‖ ≤ L*‖t • u‖)
    (hj : ∀ i, A i 0 = (EuclideanSpace.proj i).comp J)
    (he : ‖K-J‖ ≤ ε) (hu : ‖u‖ ≤ r) (hL : 0 ≤ L)
    (hk : ∀ i, γ ≤ K u i) (hg : 0 < γ-ε*r-L*r^2/2) :
    univ.inf' univ_nonempty (fun i => f i x) < univ.inf' univ_nonempty (fun i => f i (x+u)) := by
  apply strictMinimum _ hg
  intro i
  have ht := (abs_le.mp (HistoricalFormation.smooth (hd i) (hl i))).1
  rw [hj] at ht
  exact HistoricalFormation.cone hu hL (rowNorm he i) (hk i) (by linarith)

end RenewableSelfRevision.HistoricalGradientAudit

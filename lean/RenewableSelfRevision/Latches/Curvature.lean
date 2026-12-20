import RenewableSelfRevision.Latches.Dimension
noncomputable section
namespace RenewableSelfRevision.Latches
open Filter Set Topology RenewableSelfRevision.Learning
open NormedSpace
open scoped ENNReal Classical

section Single
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

theorem powers (L : A →L[ℝ] ℝ) (Q R : A) (t h : ℝ) (m : ℕ) :
    iteratedDeriv m (fun x : ℝ => response L (Q+x • R) t) h =
    L (iteratedFDeriv ℝ m (exp ℝ) (t • (Q+h • R)) (fun _ => t • R)) := by
  let H := (ContinuousLinearMap.id ℝ ℝ).smulRight (t • R)
  let F := fun z : A => exp ℝ (t • Q + z)
  have hc : ContDiff ℝ m (exp ℝ : A → A) :=
    contDiff_iff_contDiffAt.mpr fun x => (exp_analytic x).contDiffAt
  have hf : ContDiff ℝ m F := hc.comp (contDiff_const.add contDiff_id)
  have he (x : ℝ) : t • (Q+x • R) = t • Q + H x := by
    rw [smul_add,smul_comm t x]; rfl
  have hh : (fun x : ℝ => response L (Q+x • R) t) = L ∘ (F ∘ H) := by
    funext x; rw [response,he]; rfl
  rw [hh,iteratedDeriv_eq_iteratedFDeriv,
    L.iteratedFDeriv_comp_left (hf.comp H.contDiff).contDiffAt le_rfl,
    H.iteratedFDeriv_comp_right hf _ le_rfl,he]
  simp only [F,iteratedFDeriv_comp_add_left]
  simp [H]

theorem third (A : Type*) [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    {M : ℝ} (hM : 0 < M) :
    ∃ C > (0:ℝ), ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ (L : A →L[ℝ] ℝ) (Q R : A) (h : ℝ),
      ‖L‖ ≤ M → ‖Q‖ ≤ M → ‖R‖ ≤ M → |h| ≤ 1 →
        |iteratedDeriv 3 (fun x : ℝ => response L (Q+x • R) t) h| ≤ C*t^3 := by
  have hc : ContDiff ℝ ((3:ℕ) : WithTop ℕ∞) (exp ℝ : A → A) :=
    contDiff_iff_contDiffAt.mpr fun x => (exp_analytic x).contDiffAt
  let D := iteratedFDeriv ℝ 3 (exp ℝ : A → A)
  have hd : Continuous D := hc.continuous_iteratedFDeriv le_rfl
  let K := ‖D 0‖ + 1
  have hk : 0 < K := by unfold K; positivity
  obtain ⟨r, hr, hw⟩ := Metric.eventually_nhds_iff.mp
    (hd.norm.continuousAt.eventually (gt_mem_nhds (show ‖D 0‖ < K by unfold K; linarith)))
  have hp : 0 < M+M := by positivity
  refine ⟨K*M^4,by positivity,?_⟩
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (div_pos hr hp))] with t ht ht'
  change 0 < t at ht
  change t < r/(M+M) at ht'
  intro L Q R h hL hQ hR hh
  have hz : dist (t • (Q+h • R)) 0 < r := by
    rw [dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos ht]
    apply lt_of_le_of_lt _ ((lt_div_iff₀ hp).mp ht')
    apply mul_le_mul_of_nonneg_left _ ht.le
    apply (norm_add_le ..).trans
    rw [norm_smul,Real.norm_eq_abs]
    exact add_le_add hQ ((mul_le_of_le_one_left (norm_nonneg _) hh).trans hR)
  have hw' : ‖D (t • (Q+h • R))‖ ≤ K := (hw hz).le
  rw [powers,← Real.norm_eq_abs]
  apply le_trans (L.le_of_opNorm_le hL _)
  have hl := (D (t • (Q+h • R))).le_opNorm (fun _ => t • R)
  simp only [Finset.prod_const, Finset.card_univ,Fintype.card_fin,norm_smul,
    Real.norm_eq_abs,abs_of_pos ht] at hl
  have hn := mul_le_mul hw' (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_left hR ht.le) 3) (by positivity) hk.le
  exact (mul_le_mul_of_nonneg_left (hl.trans hn) hM.le).trans_eq (by ring)
end Single
namespace Families
variable {I : Type*} (A : I → Type*) [∀ i, NormedRing (A i)] [∀ i, NormedAlgebra ℝ (A i)]
    [∀ i, NormOneClass (A i)] [∀ i, CompleteSpace (A i)]

theorem third_dimension {M : ℝ} (hM : 0 < M) :
    ∃ C > (0:ℝ), ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ (i : I) (L : A i →L[ℝ] ℝ) (Q R : A i) (h : ℝ),
      ‖L‖ ≤ M → ‖Q‖ ≤ M → ‖R‖ ≤ M → |h| ≤ 1 →
        |iteratedDeriv 3 (fun x : ℝ => response L (Q+x • R) t) h| ≤ C*t^3 := by
  obtain ⟨C,hC,h⟩ := third (lp A ∞) hM
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with t ht
  intro i L Q R x hL hQ hR hx
  have ha := ht _ _ _ x ((linear_bound A i L).trans hL)
    ((embed_norm A i Q).trans_le hQ) ((embed_norm A i R).trans_le hR) hx
  simpa only [value] using ha

end Families
end RenewableSelfRevision.Latches

import RenewableSelfRevision.Sparse.Gap

noncomputable section
namespace RenewableSelfRevision.Sparse
open Finset Matrix Relation Filter Real Module
open scoped Classical Topology ENNReal
variable {S : Type*} [Fintype S] [DecidableEq S]
  {K Q : Matrix S S ℝ} {μ v : S → ℝ} {R : ℝ} {o : S} {m : ℕ}

theorem separated_radius (hs : separated K v R o m) (hr : 0 < R)
    (hv : ∀ i, 0 < v i) (he : K *ᵥ v = R • v) : radius K = R := by
  have hz : (R:ℂ) ∈ spectrum ℂ (K.map Complex.ofReal) := by
    rw [←Matrix.spectrum_toLin']
    apply End.HasEigenvalue.mem_spectrum
    apply End.hasEigenvalue_of_hasEigenvector (x:=fun i => (v i:ℂ))
    refine ⟨End.mem_eigenspace_iff.mpr ?_,?_⟩
    · funext i
      simpa [Matrix.toLin'_apply,mulVec,dotProduct] using congrArg Complex.ofReal (congrFun he i)
    intro h
    simpa [(hv o).ne'] using congrFun h o
  have hh : spectralRadius ℂ (K.map Complex.ofReal) = ENNReal.ofReal R := by
    rw [spectralRadius]
    apply le_antisymm
    · refine iSup₂_le fun z h => ?_
      rw [ENNReal.coe_nnreal_eq]
      apply ENNReal.ofReal_le_ofReal
      rcases lt_or_ge ‖z‖ R with h'|h'
      · exact h'.le
      change ‖z‖ ≤ R
      rw [peripheral hs hr hv he h h',Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
    refine le_iSup₂_of_le (R:ℂ) hz ?_
    rw [ENNReal.coe_nnreal_eq]
    simp [Real.norm_eq_abs,abs_of_pos hr]
  rw [radius,hh,ENNReal.toReal_ofReal hr.le]

theorem Mixing.separate (h : Mixing Q μ) (o : S) :
    ∃ m : ℕ, 0 < m ∧ separated Q 1 1 o m := by
  have he (i j : S) : Tendsto (fun n : ℕ => |centered Q 1 o n i j|) atTop (𝓝 0) := by
    simpa [centered] using ((h.limit i j).sub (h.limit o j)).abs
  have hh (i : S) : Tendsto (fun n : ℕ => ∑ j, |centered Q 1 o n i j|) atTop (𝓝 0) := by
    simpa using tendsto_finset_sum univ (fun j _ => he i j)
  have ht : ∀ᶠ n in atTop, separated Q 1 1 o n := by
    simp only [separated,one_pow]
    exact eventually_all.mpr fun i => (hh i).eventually (gt_mem_nhds one_pos)
  exact ((eventually_gt_atTop 0).and ht).exists

theorem separation_stable {M : ℝ → Matrix S S ℝ} {w : ℝ → S → ℝ} {r : ℝ → ℝ}
    (hs : separated Q 1 1 o m)
    (hM : ∀ i j, Tendsto (fun p => M p i j) (𝓝 0) (𝓝 (Q i j)))
    (hw : ∀ i, Tendsto (fun p => w p i) (𝓝 0) (𝓝 1)) (hr : Tendsto r (𝓝 0) (𝓝 1)) :
    ∀ᶠ p in 𝓝 0, separated (M p) (w p) (r p) o m := by
  have hp (n : ℕ) (i j : S) :
      Tendsto (fun p => (M p ^ n) i j) (𝓝 0) (𝓝 ((Q ^ n) i j)) := by
    induction n generalizing i j with
    | zero => simp
    | succ n ih =>
      simp only [pow_succ,Matrix.mul_apply]
      exact tendsto_finset_sum univ fun k _ => (ih i k).mul (hM k j)
  refine eventually_all.mpr fun i => ?_
  have he (j : S) : Tendsto (fun p => |centered (M p) (w p) o m i j|) (𝓝 0)
      (𝓝 |centered Q 1 o m i j|) :=
    ((hp m i j).sub (((hw i).div (hw o) one_ne_zero).mul (hp m o j))).abs
  obtain ⟨c,hc,hc'⟩ := exists_between (hs i)
  filter_upwards [(tendsto_finset_sum univ (fun j _ => he j)).eventually (gt_mem_nhds hc),
    (hr.pow m).eventually (lt_mem_nhds hc')] with p h₁ h₂
  exact h₁.trans h₂

variable [Nonempty S]

theorem Mixing.simple (h : Mixing Q μ) (hq : Stochastic Q) :
    Q.charpoly.rootMultiplicity 1 = 1 := by
  have hh (n : ℕ) {x : S → ℝ} (hx : ((Q.toLin' - (1:ℝ) • 1)^n) x = 0) :
      ∃ c : ℝ, x = c • (1:S → ℝ) := by
    induction n generalizing x with
    | zero =>
      rw [pow_zero,Module.End.one_apply] at hx
      exact ⟨0,by rw [hx,zero_smul]⟩
    | succ n ih =>
      rw [pow_succ,Module.End.mul_apply] at hx
      obtain ⟨c,hc⟩ := ih hx
      rw [one_smul,LinearMap.sub_apply,Module.End.one_apply,Matrix.toLin'_apply] at hc
      have hz := congrArg (fun y => μ ⬝ᵥ y) hc
      simp only [dotProduct_sub,dotProduct_mulVec,h.stationary,sub_self,dotProduct_smul,
        h.total hq,smul_eq_mul,mul_one] at hz
      rw [←hz,zero_smul] at hc
      exact ⟨_,h.harmonic _ (sub_eq_zero.mp hc)⟩
  have he : Module.End.maxGenEigenspace Q.toLin' 1 = Submodule.span ℝ {(1:S → ℝ)} := by
    ext x
    rw [End.mem_maxGenEigenspace,Submodule.mem_span_singleton]
    constructor
    · rintro ⟨n,hn⟩
      obtain ⟨c,hc⟩ := hh _ hn
      exact ⟨c,hc.symm⟩
    rintro ⟨c,rfl⟩
    exact ⟨1,by simp [Matrix.toLin'_apply,hq.2]⟩
  rw [←Matrix.charpoly_toLin',←LinearMap.finrank_maxGenEigenspace_eq,he]
  exact finrank_span_singleton one_ne_zero

end RenewableSelfRevision.Sparse

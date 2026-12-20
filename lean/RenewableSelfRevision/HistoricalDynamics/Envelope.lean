import RenewableSelfRevision.HistoricalDynamics.Descendants
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

noncomputable section
namespace RenewableSelfRevision.HistoricalDynamics.Descendants
open Set Matrix Real Finset Sparse

def homogeneous (ρ : ℝ) : Matrix Unit Unit ℝ := Matrix.of fun _ _ => ρ

def scalar (ρ : ℝ) := survival (homogeneous ρ) ()

variable {ρ : ℝ}

theorem scalarFixed (hr : 0 ≤ ρ) : scalar ρ = 1 - exp (-(ρ * scalar ρ)) := by
  have hh := congrFun (fixed (K := homogeneous ρ) (fun _ _ => hr)) ()
  simpa [scalar,step,homogeneous,mulVec,dotProduct] using hh.symm

theorem scalarLower (hr : 1 < ρ) : (ρ-1)/ρ ≤ scalar ρ := by
  have hp : 0 < ρ := by linarith
  have hh : homogeneous ρ *ᵥ (fun _ => (1:ℝ)) = ρ • (fun _ => (1:ℝ)) := by
    ext; simp [homogeneous,mulVec,dotProduct]
  have hw := subsolution (K := homogeneous ρ) (fun _ _ => hp.le)
    (fun _ => zero_lt_one) hh hr ((ρ-1)/ρ) (div_pos (by linarith) hp) (by simp) ()
  simpa [scalar] using hw

variable {S : Type*} [Fintype S] [Nonempty S] {K : Matrix S S ℝ} (hk : NN K)
  {v : S → ℝ} (hv : ∀ i, 0 < v i) (he : K *ᵥ v = ρ • v)
include hk hv he

omit [Nonempty S] in
theorem envelopeLower (hr : 0 ≤ ρ) (M : ℝ) (hm : ∀ j, v j ≤ M) (i : S) :
    (scalar ρ / M)*v i ≤ survival K i := by
  have hm' : 0 < M := (hv i).trans_le (hm i)
  have hs : scalar ρ ∈ Icc (0:ℝ) 1 := bounds (K := homogeneous ρ) (fun _ _ => hr) ()
  let c := scalar ρ / M
  have hw (j : S) : c*v j = v j/M * scalar ρ := by unfold c; ring
  have hj (j : S) : v j/M ∈ Icc (0:ℝ) 1 :=
    ⟨(div_pos (hv _) hm').le, (div_le_one hm').mpr (hm _)⟩
  apply below hk (w := c • v) _ _ i
  · intro j
    rw [Pi.smul_apply,smul_eq_mul,hw]
    exact mul_le_one₀ (hj _).2 hs.1 hs.2
  intro j
  rw [step,Matrix.mulVec_smul,he,Pi.smul_apply,Pi.smul_apply,Pi.smul_apply]
  simp only [smul_eq_mul]
  rw [mul_left_comm c ρ,hw]
  have hx := convexOn_exp.2 (Set.mem_univ (-(ρ * scalar ρ))) (Set.mem_univ (0 : ℝ))
    (hj j).1 (sub_nonneg.mpr (hj j).2) (by ring)
  simp only [smul_eq_mul,mul_zero,add_zero,exp_zero,mul_one] at hx
  rw [show -(ρ * (v j / M * scalar ρ)) = v j / M * -(ρ * scalar ρ) by ring]
  linarith [congrArg (fun x => v j/M * x) (scalarFixed hr)]

theorem envelopeUpper (hr : 0 ≤ ρ) (m : ℝ) (h0 : 0 < m) (hm : ∀ j, m ≤ v j) (j : S) :
    survival K j ≤ (scalar ρ / m)*v j := by
  obtain ⟨i,hi,hu⟩ := maximum hk hv he
  have hh : survival K i ≤ scalar ρ := by
    refine below (K := homogeneous ρ) (fun _ _ => hr) (w := fun _ => survival K i)
      (fun _ => (bounds hk _).2) ?_ ()
    intro _
    simpa [step,homogeneous,mulVec,dotProduct] using hu
  exact (div_le_iff₀ (hv j)).mp ((hi _).trans
    ((div_le_div_of_nonneg_left (bounds hk i).1 h0 (hm i)).trans (div_le_div_of_nonneg_right hh h0.le)))

omit hv he in
theorem criterion [DecidableEq S] (hirr : ∀ i j, reach K i j) (i : S) :
    0 < survival K i ↔ 1 < radius K := by
  obtain ⟨w,_,hw,_,hw',_⟩ := irreducible_vectors hk hirr
  constructor
  · intro h
    by_contra! h'
    exact h.ne' (dies hk hw hw' h' i)
  · intro hr
    obtain ⟨j,_,hj⟩ := univ.exists_max_image w univ_nonempty
    have hs : 0 < scalar (radius K) :=
      (div_pos (sub_pos.mpr hr) (zero_lt_one.trans hr)).trans_le (scalarLower hr)
    exact (mul_pos (div_pos hs (hw j)) (hw i)).trans_le
      (envelopeLower hk hw hw' (zero_lt_one.trans hr).le (w j) (fun x => hj x (mem_univ x)) i)

end RenewableSelfRevision.HistoricalDynamics.Descendants

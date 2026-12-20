import RenewableSelfRevision.Sparse.Separation
import RenewableSelfRevision.Sparse.Taylor

/-! Spectral expansion and growth from every nonzero nonnegative start. -/
noncomputable section
namespace RenewableSelfRevision.Sparse
open Finset Matrix Relation Filter Real Asymptotics
open scoped Classical Topology
variable {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
  {Q : Matrix S S ℝ} (H : Matrix S S ℝ) {μ : S → ℝ}

omit [Fintype S] [DecidableEq S] [Nonempty S] in
theorem mix_limit (Q : Matrix S S ℝ) (i j : S) :
    Tendsto (fun p => mix Q H p i j) (𝓝 0) (𝓝 (Q i j)) := by
  simp only [mix,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  simpa using (((tendsto_const_nhds (x:=(1:ℝ))).sub (tendsto_id : Tendsto id (𝓝 (0:ℝ)) (𝓝 0))).mul_const
    (Q i j)).add ((tendsto_id : Tendsto id (𝓝 (0:ℝ)) (𝓝 0)).mul_const (H i j))

theorem response (hq : Stochastic Q) (h : Mixing Q μ) :
    ∃ (v : ℝ → S → ℝ) (f : ℝ → ℝ),
      v 0 = 1 ∧ AnalyticAt ℝ v 0 ∧ HasDerivAt v (potential Q μ (H *ᵥ 1)) 0 ∧
      (∀ p, μ ⬝ᵥ v p = 1) ∧ f 0 = 1 - isolated H μ ∧ AnalyticAt ℝ f 0 ∧
      HasDerivAt f (correction Q H μ) 0 ∧ ∀ᶠ p in 𝓝 0,
        (∀ i, 0 < v p i) ∧ 0 < 1-p*f p ∧ mix Q H p *ᵥ v p = (1-p*f p) • v p ∧
        radius (mix Q H p) = 1-p*f p ∧
        ∀ z ∈ spectrum ℂ ((mix Q H p).map Complex.ofReal), z ≠ ((1-p*f p:ℝ):ℂ) → ‖z‖ < 1-p*f p := by
  obtain ⟨v,f,hv,ha,hd,ht,hf,hb,hc,he⟩ := branch H hq h
  let o := Classical.arbitrary S
  obtain ⟨m,_,hs⟩ := h.separate o
  have hw (i : S) : Tendsto (fun p => v p i) (𝓝 0) (𝓝 1) := by
    simpa [hv] using ((analyticAt_pi_iff.mp ha) i).continuousAt.tendsto
  have hr : Tendsto (fun p => 1-p*f p) (𝓝 0) (𝓝 1) := by
    simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub (tendsto_id.mul hb.continuousAt.tendsto)
  refine ⟨v,f,hv,ha,hd,ht,hf,hb,hc,?_⟩
  filter_upwards [he,separation_stable hs (mix_limit H Q) hw hr] with p hh hg
  exact ⟨hh.1,hh.2.1,hh.2.2,separated_radius hg hh.2.1 hh.1 hh.2.2,
    fun z hz hn => lt_of_not_ge fun hl => hn (peripheral hg hh.2.1 hh.1 hh.2.2 hz hl)⟩

def prediction (Q H : Matrix S S ℝ) (μ : S → ℝ) (p : ℝ) :=
  (1-isolated H μ)*p + ((1-isolated H μ)^2/2 + correction Q H μ)*p^2

theorem sparse (hq : Stochastic Q) (h : Mixing Q μ) :
    (fun p : ℝ => -log (radius (mix Q H p)) - prediction Q H μ p) =O[𝓝 0]
      (fun p => p^3) := by
  obtain ⟨_,f,_,_,_,_,hf,hb,hc,he⟩ := response H hq h
  refine (log_analytic hf hb hc).congr' ?_ EventuallyEq.rfl
  filter_upwards [he] with p hp
  rw [hp.2.2.2.1,prediction]

theorem sparse_growth (hq : Stochastic Q) (h : Mixing Q μ) (hh : NN H) :
    ∀ᶠ p in 𝓝[≥] 0, ∀ u : S → ℝ, 0 ≤ u → (∃ i, 0 < u i) →
      (∀ n, 0 < survival (mix Q H p) u n) ∧
      Tendsto (fun n : ℕ => log (survival (mix Q H p) u n) / n) atTop
        (𝓝 (log (radius (mix Q H p)))) := by
  obtain ⟨v,f,_,_,_,_,_,_,_,he⟩ := response H hq h
  filter_upwards [he.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show (0:ℝ) < 1 from one_pos))] with p hp hp0 hp1
  intro u hu hs
  rw [hp.2.2.2.1]
  exact eigen_growth (mix_nn hq.1 hh hp0 hp1.le) hp.2.1 hp.1 hp.2.2.1 hu hs

end RenewableSelfRevision.Sparse

import RenewableSelfRevision.HistoricalBasal.Passage
import RenewableSelfRevision.HistoricalCore.H02
import RenewableSelfRevision.Counting.Restart
import RenewableSelfRevision.Sparse.Positive
import RenewableSelfRevision.Predictor.Terminal

noncomputable section
namespace RenewableSelfRevision.HistoricalBasal.Kernel
open Filter MeasureTheory Set Real Predictor
open scoped Classical ENNReal Matrix Matrix.Norms.Operator Topology

theorem thinning {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (N J : Ω → ℕ) {u : ℝ} (hN : Measurable N)
    (h : ∀ n,μ.real {x | N x=n} = poisson u n) (hJ : ∀ x,J x ≤ N x)
    {A : Set Ω} {k : ℕ} (hA : ∀ x ∈ A,k ≤ J x) :
    μ.real A ≤ tail u k := by
  let f := fun n => {x | N x=n}
  let U := ⋃ i ∈ Finset.range k,f i
  have hh (i : ℕ) : MeasurableSet (f i) := hN (measurableSet_singleton i)
  have he : MeasurableSet U := MeasurableSet.biUnion ((Finset.range k).countable_toSet)
    fun i _ => hh i
  have hs : A ⊆ Uᶜ := by
    intro x hx hu
    obtain ⟨i,hi,hi'⟩ := Set.mem_iUnion₂.mp hu
    have hu' : N x=i := hi'
    exact (hA _ hx).not_gt ((hJ x).trans_lt (hu' ▸ Finset.mem_range.mp hi))
  have hd : Set.PairwiseDisjoint (↑(Finset.range k)) f := by
    intro i _ j _ hn
    exact Set.disjoint_left.mpr fun x hi hj => hn ((show N x=i from hi).symm.trans hj)
  apply (measureReal_mono (μ:=μ) hs).trans_eq
  rw [measureReal_compl he,measureReal_univ_eq_one,measureReal_biUnion_finset hd (fun i _ => hh i)]
  simp [f,h,tail]

theorem single {u : ℝ} : tail u 1 = 1-exp (-u) ∧ tail u 1 ≤ u := by
  have he : tail u 1 = 1-exp (-u) := by simp [tail,poisson]
  exact ⟨he,by linarith [add_one_le_exp (-u)]⟩

variable {S : Type} [Fintype S] {X : Type*} [TopologicalSpace X]

def protocol (init : X → Matrix S S ℝ) :
    List ((X → Matrix S S ℝ) × ℝ × Matrix S S ℝ) → X → Matrix S S ℝ
  | [] => init
  | (G,t,K)::w => fun x => protocol init w x * flow (G x) t * K

theorem profile (init : X → Matrix S S ℝ) (hi : Continuous init)
    (w : List ((X → Matrix S S ℝ) × ℝ × Matrix S S ℝ))
    (h : ∀ e ∈ w,Continuous e.1) : Continuous (protocol init w) := by
  induction w with
  | nil => exact hi
  | cons e w ih =>
    obtain ⟨G,t,K⟩ := e
    rw [protocol]
    exact (flow_product t (ih fun i hu => h i (List.mem_cons_of_mem _ hu))
      (h _ (List.mem_cons_self ..))).mul continuous_const

theorem binary {L : ℝ → Bool} {a b x y : ℝ} (h : ContinuousOn L (Icc a b))
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) : L x = L y :=
  isPreconnected_Icc.constant h hx hy

theorem mortality {K : Matrix S S ℝ} {d : ℝ} (hk : Sparse.NN K) (hd : 0 < d)
    (hr : ∀ i, ∑ j,K i j ≤ 1-d) :
    spectralRadius ℂ (K.map Complex.ofReal) ≤ ENNReal.ofReal (1-d) ∧
    ENNReal.ofReal (1-d) < 1 := by
  have hw : K *ᵥ (1:S → ℝ) ≤ (1-d) • (1:S → ℝ) := by
    intro i
    simpa [Matrix.mulVec,dotProduct] using hr i
  constructor
  · rw [spectralRadius]
    refine iSup₂_le fun z hz => ?_
    rw [ENNReal.coe_nnreal_eq]
    exact ENNReal.ofReal_le_ofReal (Sparse.spectrum_bound hk (fun _ => one_pos) hw hz)
  exact ((ENNReal.ofReal_lt_ofReal_iff one_pos).mpr (by linarith : 1-d < 1)).trans_eq
    ENNReal.ofReal_one

theorem rare_limit {f : ℝ} (hf : 0 < f) :
    Tendsto (fun r : ℝ => r/(r+f)) (𝓝[>] 0) (𝓝 0) := by
  have h : ContinuousAt (fun r : ℝ => r/(r+f)) 0 := by
    fun_prop (disch := simp [hf.ne'])
  simpa using (h.continuousWithinAt (s:=Set.Ioi 0)).tendsto

theorem eventual {r f : ℝ} (hr : 0 < r) (hf : 0 < f) :
    Tendsto (Renewal.pulse r f) atTop (𝓝 (r/(r+f))) := by
  have he : Tendsto (fun t : ℝ => -(r+f)*t) atTop atBot := by
    simpa only [neg_mul] using tendsto_neg_atTop_atBot.comp
      (tendsto_id.const_mul_atTop (add_pos hr hf))
  simp_rw [show Renewal.pulse r f = fun t => r/(r+f)*(1-exp (-(r+f)*t)) by
    ext t; rw [Renewal.pulse_eq t hr hf.le]]
  simpa using ((tendsto_const_nhds (x:=(1:ℝ))).sub (tendsto_exp_atBot.comp he)).const_mul (r/(r+f))

end RenewableSelfRevision.HistoricalBasal.Kernel

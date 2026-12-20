import RenewableSelfRevision.Nonlinear.Gronwall

/-! Uniform approximation for all grids meeting a local tolerance. Both
directions of the comparison are explicit, so the grid need not include
the terminal time of the limiting path. -/
noncomputable section
namespace RenewableSelfRevision.Nonlinear
open Wiener Coefficient Set Real Filter Topology
open scoped NNReal Classical
variable {κ : Type*} [Fintype κ] {T : ℝ} {n : ℕ} {Δ ω η ε : ℝ}
  {K : ℝ≥0} {b : (κ → ℝ) → (κ → ℝ)} {t : ℕ → Time T} {q : ℕ → ℕ}
  {z y : ℕ → κ → ℝ} (x : κ → ℝ) (w : Path κ T)

omit [Fintype κ] in
theorem Euler.dense (h : Euler n b t q z y) (hm : Mesh n t q Δ) (hd : 0 ≤ Δ)
    (ht : T-(t n).val ≤ Δ) (s : Time T) : ∃ i ≤ n, dist (t i) s ≤ Δ := by
  rcases le_total s (t n) with hs|hs
  · exact h.near hm hd le_rfl s hs
  · refine ⟨n,le_rfl,?_⟩
    rw [dist_comm,Subtype.dist_eq,Real.dist_eq,
      abs_of_nonneg (sub_nonneg.mpr (show (t n).val ≤ s.val from hs))]
    linarith [s.property.2]

theorem grid_accuracy (hb : LipschitzWith K b) (he : 0 < ε) :
    ∃ d > 0, ∀ {n t q z y}, Euler (T:=T) n b t q z y → Mesh n t q d →
      dist (y 0) x ≤ d → (∀ i ≤ n, dist (z i) (center w (t i)) ≤ d) →
      ∀ i ≤ n, ∀ s : Time T, dist (t i) s ≤ d → dist (y i) (flow b x w s) < ε := by
  let c := exp (2*K*T)
  have hc : 0 < c := exp_pos _
  let a := ε/(6*c)
  have ha : 0 < a := by unfold a; positivity
  obtain ⟨d₁,h1,hp⟩ := osc_exists (center w+integ b (flow b x w)) ha
  obtain ⟨d₂,h2,hf⟩ := osc_exists (flow b x w) ha
  let d := min a (min d₁ d₂)
  have hd : 0 < d := lt_min ha (lt_min h1 h2)
  have hl : d ≤ a := min_le_left ..
  have hr : d ≤ min d₁ d₂ := min_le_right ..
  have hp' : Osc (center w+integ b (flow b x w)) d a :=
    fun r s hs => hp r s (hs.trans (hr.trans (min_le_left ..)))
  have hf' : Osc (flow b x w) d a :=
    fun r s hs => hf r s (hs.trans (hr.trans (min_le_right ..)))
  refine ⟨d,hd,?_⟩
  intro n t q z y h hm hx hz i hi s hs
  refine (dist_triangle _ (flow b x w (t i)) _).trans_lt
    ((add_le_add le_rfl (hf' _ _ hs)).trans_lt
      ((h.estimate hb hm hd.le ha.le hp' hf' hz hi).trans_lt ?_))
  have he' : a*(6*c) = ε := div_mul_cancel₀ _ (by positivity)
  change (dist (y 0) x + 2*d + 2*a) * c < ε
  rw [← he']
  apply lt_of_lt_of_eq (b:=6*a*c)
  · exact mul_lt_mul_of_pos_right (by linarith) hc
  · ring

def Matched (v : Path κ T) (n : ℕ) (t : ℕ → Time T) (y : ℕ → κ → ℝ) (ε : ℝ) :=
  (∀ i ≤ n, dist (y i) (v (t i)) < ε) ∧
  (∀ s : Time T, ∃ i ≤ n, dist (y i) (v s) < ε) ∧
  (∀ s : Time T, s.val = T → dist (y n) (v s) < ε)

theorem euler_accuracy (hb : LipschitzWith K b) (he : 0 < ε) :
    ∃ d > 0, ∀ {n t q z y}, Euler (T:=T) n b t q z y → Mesh n t q d →
      T-(t n).val ≤ d → dist (y 0) x ≤ d → (∀ i ≤ n, dist (z i) (center w (t i)) ≤ d) →
      Matched (flow b x w) n t y ε := by
  obtain ⟨d,hd,h⟩ := grid_accuracy x w hb he
  refine ⟨d,hd,?_⟩
  intro n t q z y hh hm ht hx hz
  have he' := h hh hm hx hz
  refine ⟨fun i hi => he' i hi _ (by simpa using hd.le),?_,?_⟩
  · intro s
    obtain ⟨i,hi,hs⟩ := hh.dense hm hd.le ht s
    exact ⟨i,hi,he' i hi s hs⟩
  · intro s hs
    refine he' n le_rfl s ?_
    rw [dist_comm,Subtype.dist_eq,Real.dist_eq,hs,abs_of_nonneg (sub_nonneg.mpr (t n).property.2)]
    exact ht

theorem euler_limit {ι : Type*} {l : Filter ι} (hb : LipschitzWith K b)
    {n : ι → ℕ} {t : ι → ℕ → Time T} {q : ι → ℕ → ℕ}
    {y z : ι → ℕ → κ → ℝ} {d : ι → ℝ}
    (hh : ∀ᶠ i in l, Euler (n i) b (t i) (q i) (z i) (y i))
    (hm : ∀ᶠ i in l, Mesh (n i) (t i) (q i) (d i))
    (ht : Tendsto (fun i => (t i (n i)).val) l (𝓝 T))
    (hx : Tendsto (fun i => y i 0) l (𝓝 x))
    (hz : ∀ᶠ i in l, ∀ j ≤ n i, dist (z i j) (center w (t i j)) ≤ d i)
    (hd : Tendsto d l (𝓝 0)) (he : 0 < ε) :
    ∀ᶠ i in l, Matched (flow b x w) (n i) (t i) (y i) ε := by
  obtain ⟨r,hr,h⟩ := euler_accuracy x w hb he
  filter_upwards [hh,hm,hz,hd.eventually_lt_const hr,Metric.tendsto_nhds.mp hx r hr,
    ht.eventually_const_lt (show T-r < T by linarith)] with i hi hmi hzi hdi hxi hti
  exact h hi (fun j hj => (hmi j hj).trans hdi.le) (by linarith) hxi.le
    (fun j hj => (hzi j hj).trans hdi.le)

end RenewableSelfRevision.Nonlinear

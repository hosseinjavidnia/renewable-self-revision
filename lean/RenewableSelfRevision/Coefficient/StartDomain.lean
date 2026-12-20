import RenewableSelfRevision.Coefficient.Moment

/-!
# Compact starts and vanishing enlargement

At tolerance ε the forced coordinates start ε higher and the region admits a
coordinatewise excess of 2ε. Even boundary starts are then positive-mass sections.
As ε decreases these translated events decrease to the actual section.
-/

namespace RenewableSelfRevision.Coefficient
open Filter Set MeasureTheory RenewableSelfRevision.Wiener RenewableSelfRevision.LogConcave
open scoped NNReal Topology

variable {I F κ : Type*} {ε δ : ℝ}

def startDomain (G : Set (I ⊕ F → ℝ)) : Set (I → ℝ) :=
  {y | Sum.elim y (fun _ => 0) ∈ G}

theorem startDomain_compact {G : Set (I ⊕ F → ℝ)} (hk : IsCompact G) (hd : Downward G)
    (hn : ∀ g ∈ G, 0 ≤ g) : IsCompact (startDomain G) := by
  let f (g : I ⊕ F → ℝ) (i : I) := g (.inl i)
  have he : startDomain G = f '' G := by
    ext y
    constructor
    · intro hy
      exact ⟨Sum.elim y (fun _ => 0), hy, rfl⟩
    · rintro ⟨g,hg,rfl⟩
      refine hd _ hg _ ?_ ?_
      · rintro (i|j)
        · exact hn _ hg (.inl i)
        · exact le_rfl
      · rintro (i|j)
        · exact le_rfl
        · exact hn _ hg (.inr j)
  rw [he]
  exact hk.image (continuous_pi fun i => continuous_apply (Sum.inl i : I ⊕ F))

theorem startDomain_convex {G : Set (I ⊕ F → ℝ)} (hG : Convex ℝ G) :
    Convex ℝ (startDomain G) := by
  intro u hu v hv a b ha hb hab
  change Sum.elim (a • u + b • v) (fun _ => 0) ∈ G
  convert hG (show Sum.elim u (fun _ => 0) ∈ G from hu)
    (show Sum.elim v (fun _ => 0) ∈ G from hv) ha hb hab using 1
  ext i
  cases i <;> simp

def excess (ε : ℝ) (x : κ → ℝ) (i : κ) : ℝ := max 0 (x i - 2*ε)

def enlarged (G : Set (κ → ℝ)) (ε : ℝ) : Set (κ → ℝ) :=
  {x | 0 ≤ x ∧ excess ε x ∈ G}

theorem enlarged_closed {G : Set (κ → ℝ)} (hc : IsClosed G) (ε : ℝ) :
    IsClosed (enlarged G ε) :=
  (isClosed_le continuous_const continuous_id).inter (hc.preimage
    (continuous_pi fun i => continuous_const.max ((continuous_apply i).sub continuous_const)))

theorem enlarged_down {G : Set (κ → ℝ)} (hd : Downward G) (ε : ℝ) :
    Downward (enlarged G ε) := by
  intro x hx y hy hyx
  exact ⟨hy, hd _ hx.2 _ (fun _ => le_max_left _ _)
    (fun i => max_le_max le_rfl (sub_le_sub_right (hyx i) _))⟩

theorem enlarged_convex {G : Set (κ → ℝ)} (hG : Convex ℝ G)
    (hd : Downward G) (ε : ℝ) : Convex ℝ (enlarged G ε) := by
  intro u hu v hv a b ha hb hab
  refine ⟨add_nonneg (smul_nonneg ha hu.1) (smul_nonneg hb hv.1), hd _
    (hG hu.2 hv.2 ha hb hab) _ (fun _ => le_max_left _ _) (fun i => ?_)⟩
  change max 0 (a * u i + b * v i - 2*ε) ≤ a * excess ε u i + b * excess ε v i
  refine max_le (add_nonneg (mul_nonneg ha (le_max_left _ _))
    (mul_nonneg hb (le_max_left _ _))) ?_
  unfold excess
  linarith only [mul_le_mul_of_nonneg_left (le_max_right 0 (u i - 2*ε)) ha,
    mul_le_mul_of_nonneg_left (le_max_right 0 (v i - 2*ε)) hb,
    congrArg (fun t => t * ε) hab]

theorem enlarged_zero {G : Set (κ → ℝ)} (hz : 0 ∈ G) (he : 0 ≤ ε) :
    0 ∈ enlarged G ε := by
  refine ⟨le_rfl, ?_⟩
  rw [show excess ε (0 : κ → ℝ) = 0 by ext i; simp [excess, he]]
  exact hz

def raiseStart (ε : ℝ) (y : I → ℝ) (i : I) : ℝ := y i + ε

theorem raiseStart_continuous (ε : ℝ) : Continuous (raiseStart (I := I) ε) :=
  continuous_pi fun i => (continuous_apply i).add continuous_const

theorem raiseStart_convex {D : Set (I → ℝ)} (hD : Convex ℝ D) (ε : ℝ) :
    Convex ℝ (raiseStart ε '' D) := by
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ a b ha hb hab
  refine ⟨_,hD hx hy ha hb hab,?_⟩
  ext i
  simp only [raiseStart, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linarith only [congrArg (fun t => t * ε) hab]

theorem enlarged_safe {G : Set (I ⊕ F → ℝ)} (hn : ∀ g ∈ G, 0 ≤ g)
    (he : 0 ≤ ε) {x : I → ℝ} (hx : x ∈ startDomain G) :
    safeStart (enlarged G ε) ε (raiseStart ε x) := by
  have hh (i : I) : 0 ≤ x i := hn _ hx (.inl i)
  refine ⟨fun i => le_add_of_nonneg_left (hh i), ?_, ?_⟩
  · rintro (i|j)
    · exact add_nonneg (add_nonneg (hh i) he) he
    · exact mul_nonneg (by norm_num) he
  · convert (show Sum.elim x (fun _ => 0) ∈ G from hx) using 1
    ext i
    cases i with
    | inl i =>
      change max 0 (x i + ε + ε - 2*ε) = x i
      rw [show x i + ε + ε - 2*ε = x i by ring, max_eq_right (hh _)]
    | inr j => simp [excess]



variable {G : Set (I ⊕ F → ℝ)} {w : ℝ → I ⊕ F → ℝ} {y : I → ℝ} {t : ℝ}

theorem mixedPath_zero {w : ℝ → I ⊕ F → ℝ} (h : w 0 = 0) (y : I → ℝ) :
    mixedPath y w 0 = Sum.elim y (fun _ => 0) := by
  ext i
  cases i <;> simp [mixedPath, h, reflected_singleton]

theorem mixedPath_enlarged_mono (hd : Downward G) (h : δ ≤ ε)
    (hw : mixedPath (raiseStart δ y) w t ∈ enlarged G δ) :
    mixedPath (raiseStart ε y) w t ∈ enlarged G ε := by
  constructor
  · rintro (i|j)
    · exact (hw.1 (.inl i)).trans (add_le_add_right (add_le_add_left h _) _)
    · exact hw.1 (.inr j)
  · refine hd _ hw.2 _ (fun _ => le_max_left _ _) ?_
    rintro (i|j) <;> apply max_le_max le_rfl <;>
      simp only [mixedPath, raiseStart] <;> linarith

theorem mixedPath_enlarged_zero (hn : ∀ g ∈ G, 0 ≤ g) :
    mixedPath (raiseStart 0 y) w t ∈ enlarged G 0 ↔ mixedPath y w t ∈ G := by
  rw [show raiseStart 0 y = y by ext i; simp [raiseStart]]
  have he (h : 0 ≤ mixedPath y w t) : excess 0 (mixedPath y w t) = mixedPath y w t := by
    ext i
    simpa [excess] using (h i)
  exact ⟨fun h => he h.1 ▸ h.2, fun h => ⟨hn _ h, by rwa [he (hn _ h)]⟩⟩

theorem mixedPath_enlarged_closed (hc : IsClosed G) (y : I → ℝ)
    (w : ℝ → I ⊕ F → ℝ) (t : ℝ) :
    IsClosed {ε | mixedPath (raiseStart ε y) w t ∈ enlarged G ε} := by
  have hh : Continuous fun ε => mixedPath (raiseStart ε y) w t := by
    apply continuous_pi
    rintro (i|j)
    · exact (continuous_const.add continuous_id).add continuous_const
    · exact continuous_const
  exact (isClosed_le continuous_const hh).inter (hc.preimage
    (continuous_pi fun i => continuous_const.max
      (((continuous_apply i).comp hh).sub (continuous_const.mul continuous_id))))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (R : I ⊕ F → E →L[ℝ] ℝ) {T : ℝ}

def enlargedEvent (G : Set (I ⊕ F → ℝ)) (T ε : ℝ) (y : I → ℝ) :=
  continuousEvent (uses R) (enlarged G ε) T (raiseStart ε y)

theorem enlargedEvent_mono (hd : Downward G) (h : δ ≤ ε) :
    enlargedEvent R G T δ y ⊆ enlargedEvent R G T ε y :=
  fun _ hw t ht => mixedPath_enlarged_mono hd h (hw t ht)

theorem enlargedEvent_zero (hn : ∀ g ∈ G, 0 ≤ g) :
    enlargedEvent R G T 0 y = continuousEvent (uses R) G T y := by
  ext w
  exact forall_congr' fun _ => forall_congr' fun _ => mixedPath_enlarged_zero hn

theorem enlargedEvent_limit (hd : Downward G) (hn : ∀ g ∈ G, 0 ≤ g) (hc : IsClosed G)
    {e : ℕ → ℝ} (he : ∀ n, 0 ≤ e n) (hl : Tendsto e atTop (𝓝 0)) :
    (⋂ n, enlargedEvent R G T (e n) y) = continuousEvent (uses R) G T y := by
  rw [← enlargedEvent_zero R hn]
  refine Subset.antisymm ?_ (subset_iInter fun n => enlargedEvent_mono R hd (he n))
  intro w hw t ht
  exact (mixedPath_enlarged_closed hc y (uses R w) t).mem_of_tendsto hl
    (Eventually.of_forall fun n => mem_iInter.mp hw n t ht)


end RenewableSelfRevision.Coefficient

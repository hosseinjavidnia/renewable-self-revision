import RenewableSelfRevision.Markov.Uniform
import RenewableSelfRevision.Upper.Reflection

/-! Any full-length accepted history gives a bound for an arbitrary
subblock, with no bound on the number of earlier operations. -/
noncomputable section
namespace RenewableSelfRevision.Markov.Law
open RenewableSelfRevision.Reserve RenewableSelfRevision.Coefficient RenewableSelfRevision.Upper Filter Topology
variable {S A κ E : Type*} [Fintype S] [Fintype A] [Fintype κ] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (Q : Law S A) (o : S) (Y : S → A → E)
    (L : κ → S → A → List ℝ) (ℓ : κ → E →L[ℝ] ℝ)
    {G : Set (κ → ℝ)} {B T K d : ℝ} {x : κ → ℝ}

def inRegion (G : Set (κ → ℝ)) (B : ℝ) (x : κ → ℝ) :=
  ∃ g ∈ G, ∀ j, x j = B*g j

omit [Fintype κ] in
theorem outer_projection (hB : 0 < B) (hd : 0 ≤ d)
    (hu : ∀ g ∈ G, ∀ j, g j ≤ 1) (hx : inRegion G ((1+d)*B) x) :
    WithinMargin G d (fun j => x j / B) := by
  obtain ⟨g,hg,h⟩ := hx
  refine ⟨g,hg,fun j => ?_⟩
  change x j / B ≤ _
  rw [h j, mul_right_comm, mul_div_cancel_right₀ _ hB.ne']
  nlinarith only [mul_le_mul_of_nonneg_left (hu g hg j) hd]

theorem outer_block (hB : 0 < B) (hd : 0 ≤ d)
    (hu : ∀ g ∈ G, ∀ j, g j ≤ 1) (hg : Downward G) (hn : ∀ g ∈ G, 0 ≤ g)
    (hk : Q.Bounds o Y L ℓ K)
    (he : ∀ j i a, net (L j) i a = ℓ j (Y i a)) (hx : 0 ≤ x)
    {i : S} {u w v : List A}
    (hw : Q.endpoints L (inRegion G ((1+d)*B)) x i (u++w++v)) (T : ℝ) :
    (d+2*(K*K+2*K)/B,Q.scaledPath (Q.correct o Y) (Q.last i u) T B w) ∈
      relaxed T G (ContinuousLinearMap.pi ℓ) := by
  have hK := hk.pos
  refine relaxed_of_margin _ hg hn (by positivity) _ (fun t => ?_)
  have hf := hw (u ++ w.take (ticks B t)) (w.drop (ticks B t) ++ v)
    (by simp [List.append_assoc,← List.append_assoc (w.take _) (w.drop _) v])
  rw [balances_join] at hf
  refine (outer_projection hB hd hu hf).of_le_add (fun j => ?_)
  let f := Q.scaledPath (Q.correct o Y) (Q.last i u) T B w
  exact Q.reflected_upper (L j) hB (Q.balances_nn L hx i u j)
    (Q.tracks_all o Y L ℓ hk hB he _ _ _ j) t
    (RenewableSelfRevision.Wiener.prefix_bounded (RenewableSelfRevision.Wiener.project (ContinuousLinearMap.pi ℓ) T f) t j)

def outerError (d : ℝ → ℝ) (K B : ℝ) := d B + 2*(K*K+2*K)/B

theorem outer_limit {δ : ℝ → ℝ} (hd : Tendsto δ atTop (𝓝 0)) (K : ℝ) :
    Tendsto (outerError δ K) atTop (𝓝 0) := by
  simpa only [zero_add] using hd.add (tendsto_const_nhds.div_atTop
    (a := 2*(K*K+2*K)) tendsto_id)

theorem outer_inclusion (hu : ∀ g ∈ G, ∀ j, g j ≤ 1) (hg : Downward G) (hn : ∀ g ∈ G, 0 ≤ g)
    (he : ∀ j i a, net (L j) i a = ℓ j (Y i a))
    {δ : ℝ → ℝ} (hd : Tendsto δ atTop (𝓝 0)) (hd' : ∀ᶠ B in atTop, 0 ≤ δ B)
    {F : ℝ → ℝ → S → List A → Prop}
    (hs : ∀ᶠ B in atTop, ∀ ε : ℝ, 0 < ε → ∀ i w, Q.admissible i w → F B ε i w →
      ∃ x, 0 ≤ x ∧ Q.endpoints L (inRegion G ((1+δ B)*B)) x i w) :
    ∃ η : ℝ → ℝ, Tendsto η atTop (𝓝 0) ∧ ∀ T : ℝ,
      GoodBlocks Q o Y (relaxed T G (ContinuousLinearMap.pi ℓ)) η F := by
  obtain ⟨k,hk⟩ := Q.finite_channels o Y L ℓ
  refine ⟨_,outer_limit hd k,fun T => ?_⟩
  filter_upwards [hd',hs,eventually_gt_atTop (0:ℝ)] with B hdB hB hp
  intro ε hε i u w v _ ha hf
  obtain ⟨y,hy,hw⟩ := hB ε hε i _ ha hf
  exact Q.outer_block o Y L ℓ hp hdB hu hg hn hk he hy hw T

end RenewableSelfRevision.Markov.Law

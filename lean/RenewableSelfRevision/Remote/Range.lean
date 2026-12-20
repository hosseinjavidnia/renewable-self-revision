import RenewableSelfRevision.Remote.Interval
import RenewableSelfRevision.RobinPass.Scalar

/-! The two reflected coordinates record draw-up and draw-down of
the same process. Its range accounts for both orders of the two times. -/
noncomputable section
namespace RenewableSelfRevision.Remote.Killed
open Markov Markov.Law RobinPass Real Set Filter Topology MeasureTheory
open scoped Classical

variable {x d ε σ T c : ℝ} {w : C(Time T,ℝ)}

def pair (σ : ℝ) : ℝ →L[ℝ] (Bool → ℝ) :=
  ContinuousLinearMap.pi fun j => price (if j then σ else -σ)

theorem variance_plus (σ : ℝ) :
    (Wiener.energy L ((ContinuousLinearMap.proj true).comp (pair σ)) : ℝ) = σ^2 := by
  have he : (ContinuousLinearMap.proj true).comp (pair σ) = price σ := by ext; rfl
  rw [he,standard_price]

theorem plus (σ : ℝ) (w : C(Time T,ℝ)) (t : Time T) :
    Wiener.project (pair σ) T w t true = σ*w t := rfl
theorem minus (σ : ℝ) (w : C(Time T,ℝ)) (t : Time T) :
    Wiener.project (pair σ) T w t false = -(σ*w t) := by
  change -σ*w t = _
  ring

theorem reflected_range (σ d : ℝ) (hw : ∃ t, w t = 0) :
    (∀ t j, Wiener.reflectionAt 0 (Wiener.project (pair σ) T w) t j ≤ d) ↔
      ∀ t s, σ*w t-σ*w s ≤ d := by
  obtain ⟨z,hz⟩ := hw
  constructor
  · intro h t s
    rcases le_total s t with hl|hl
    · exact ((Coefficient.reflected_le_iff (Wiener.prefix_bounded _ t true)).mp
        (h t true)).2 _ ⟨⟨s,hl⟩,rfl⟩
    have hh := ((Coefficient.reflected_le_iff (Wiener.prefix_bounded _ s false)).mp
        (h s false)).2 _ ⟨⟨t,hl⟩,rfl⟩
    simp only [minus] at hh
    linarith
  intro h t j
  apply (Coefficient.reflected_le_iff (Wiener.prefix_bounded _ t j)).mpr
  constructor
  · cases j
    · simpa only [minus,Pi.zero_apply,hz,mul_zero,zero_add,zero_sub] using h z t
    simpa only [plus,Pi.zero_apply,hz,mul_zero,zero_add,sub_zero] using h t z
  rintro _ ⟨s,rfl⟩
  cases j
  · simp only [minus]; linarith [h s.val t]
  exact h _ _

def rangeEvent (σ T : ℝ) :=
  {w : C(Time T,ℝ) | ∀ t s, σ*w t-σ*w s < 1}

theorem exact_range (σ : ℝ) (hw : ∃ t, w t = 0) :
    w ∈ Service.strictEvent (pair σ) T ↔ w ∈ rangeEvent σ T := by
  constructor
  · rintro ⟨d,hd,h⟩ t s
    exact ((reflected_range σ d hw).mp h t s).trans_lt hd
  intro h
  have hn : (univ : Set (Time T)).Nonempty := ⟨hw.choose,mem_univ _⟩
  have hc : ContinuousOn (fun t => σ*w t) univ := by fun_prop
  obtain ⟨a,_,ha⟩ := isCompact_univ.exists_isMinOn hn hc
  obtain ⟨b,_,hb⟩ := isCompact_univ.exists_isMaxOn hn hc
  exact ⟨_,h b a,(reflected_range σ _ hw).mpr (fun t s =>
    sub_le_sub (hb (mem_univ t)) (ha (mem_univ s)))⟩

theorem range_mass (σ : ℝ) (ht : 0 ≤ T) :
    Service.strictMass (pair σ) L T = (Wiener.window L T).real (rangeEvent σ T) := by
  apply measureReal_congr
  filter_upwards [Wiener.window_start L ht] with w hw
  exact propext (exact_range σ ⟨_,hw⟩)

theorem contained (hd : d < 1) (σ x T : ℝ) :
    box σ x d T ⊆ rangeEvent σ T := by
  intro w hw t s
  linarith [(hw t).2,(hw s).1]

theorem locate (hw : ∃ t, w t = 0) (h : w ∈ rangeEvent σ T) :
    ∃ x ∈ Icc (0:ℝ) 1, w ∈ box σ x 1 T := by
  obtain ⟨z,hz⟩ := hw
  obtain ⟨a,_,ha⟩ := isCompact_univ.exists_isMinOn
    (show (univ : Set (Time T)).Nonempty from ⟨z,mem_univ _⟩)
    (show ContinuousOn (fun t => σ*w t) univ by fun_prop)
  have hh (t) : σ*w a ≤ σ*w t := ha (mem_univ t)
  have hz' : σ*w z = 0 := by rw [hz,mul_zero]
  refine ⟨-(σ*w a),⟨by linarith [hh z],by linarith [h z a]⟩,fun t => ?_⟩
  exact ⟨by linarith [hh t],by linarith [h t a]⟩

theorem cover (he : 0 < ε) :
    ∃ S : Finset ℝ, (∀ y ∈ S, y ∈ Icc (0:ℝ) 1) ∧
      ∀ σ T : ℝ, ∀ w : C(Time T,ℝ), (∃ t, w t = 0) → w ∈ rangeEvent σ T →
        w ∈ ⋃ y ∈ S, interiorBox σ (y+ε) (wider 1 ε) T := by
  obtain ⟨D,hD,hf,hc⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=1)).finite_cover_balls he
  refine ⟨hf.toFinset,fun y hy => hD (hf.mem_toFinset.mp hy),fun σ T w hw h => ?_⟩
  obtain ⟨x,hx,hb⟩ := locate hw h
  obtain ⟨y,hy,hy'⟩ := mem_iUnion₂.mp (hc hx)
  rw [Metric.mem_ball,Real.dist_eq,abs_lt] at hy'
  refine mem_iUnion₂.mpr ⟨y,hf.mem_toFinset.mpr hy,fun t => ?_⟩
  exact ⟨by linarith [(hb t).1],by unfold wider; linarith [(hb t).2]⟩

end RenewableSelfRevision.Remote.Killed

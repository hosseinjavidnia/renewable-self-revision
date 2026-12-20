import RenewableSelfRevision.TraceWalk.Sample
import RenewableSelfRevision.TraceWalk.Weights

/-! Squeeze the accepted walk with a face strip test at a chosen grid time. -/
noncomputable section
namespace RenewableSelfRevision.TraceWalk
open scoped Classical
variable {ι : Type*} [Fintype ι] (v m : ι → ℝ) (G : Set (ι → ℝ)) (B : ℝ)
open Markov Markov.Law Coefficient Filter Topology
variable (hv : ∀ i, 0 < v i) {G B} {x : ι → ℝ} {w : List (Step ι)}
  {T : ℝ} (t : Time T) (i : ι)

def slack (v : ι → ℝ) (B : ℝ) := 2 * error v B + B⁻¹

include hv in
theorem slack_tendsto : Tendsto (slack v) atTop (𝓝 0) := by
  simpa [slack] using ((error_tendsto v hv).const_mul 2).add
    (tendsto_inv_atTop_zero (𝕜:=ℝ))

theorem observe_upper (hb : 0 < B) (hx : 0 ≤ x) :
    Wiener.reflectionAt x (polygon v B hv T w) t i ≤
      state B x (w.take (horizon t.val (scale v B))) i + 2 * error v B := by
  let c := scale v B
  let p := polygon v B hv T w
  let k := horizon t.val c
  apply (reflected_le_iff (Wiener.prefix_bounded p t i)).mpr
  have ht : |p t i - net B (w.take k) i| ≤ error v B := tracked v hv T w hb t i
  constructor
  · have hh := state_bound (x:=x) (w.take k) hb i
    linarith only [hh,(abs_le.mp ht).2,error_nn v hv hb]
  · rintro _ ⟨s,rfl⟩
    let l := horizon s.val.val c
    have hl : l ≤ k :=
      Nat.floor_mono (mul_le_mul_of_nonneg_left (show s.val.val ≤ t.val from s.property) (sq_nonneg _))
    have hh := state_prefix (w.take k) hb hx i l
    rw [List.take_take,min_eq_left hl] at hh
    have hs : |p s.val i - net B (w.take l) i| ≤ error v B := tracked v hv T w hb s.val i
    change p t i - p s.val i ≤ _
    linarith only [hh,(abs_le.mp ht).2,(abs_le.mp hs).1]

theorem observe_lower (hb : 0 < B) :
    state B x (w.take (horizon t.val (scale v B))) i ≤
      Wiener.reflectionAt x (polygon v B hv T w) t i + slack v B := by
  let c := scale v B
  let p := polygon v B hv T w
  let k := horizon t.val c
  have hc : 0 < c := scale_pos v hv hb
  have ht : |p t i - net B (w.take k) i| ≤ error v B := tracked v hv T w hb t i
  obtain ⟨hx,hp'⟩ := reflected_bounds (Wiener.prefix_bounded p t i) (x i) (p t i)
  change state B x (w.take k) i ≤ Wiener.reflectionAt x p t i + (2*error v B + B⁻¹)
  rcases state_alternative (x:=x) (w.take k) hb i with h|⟨l,hl,h⟩
  · change x i + p t i ≤ Wiener.reflectionAt x p t i at hx
    linarith only [h,hx,error_nn v hv hb,inv_pos.mpr hb,(abs_le.mp ht).1]
  · have hl' : l ≤ k := hl.trans (List.length_take_le _ _)
    have hlt : (l:ℝ)/c^2 ≤ t.val := by
      rw [div_le_iff₀ (by positivity),mul_comm]
      exact (Nat.cast_le.mpr hl').trans
        (Nat.floor_le (mul_nonneg (sq_nonneg c) t.property.1))
    let s : Time T := ⟨l/c^2,by positivity,hlt.trans t.property.2⟩
    have hq := hp' _ (Set.mem_range_self (⟨s,hlt⟩ : Set.Iic t))
    change p t i - p s i ≤ Wiener.reflectionAt x p t i at hq
    have hs' : p s = net B (w.take l) := node v hv T w hb l rfl
    rw [hs'] at hq
    rw [List.take_take,min_eq_left hl'] at h
    linarith only [hq,h,error_nn v hv hb,(abs_le.mp ht).1]

def checked (G : Set (ι → ℝ)) (x : ι → ℝ) (i : ι) (ε B : ℝ) (k : ℕ)
    (w : List (Step ι)) := accepted G B x w ∧ state B x (w.take k) i < ε

theorem walk_tested (hx : 0 ≤ x) {γ ε : ℝ} (hg : Joint.Geometry G γ) (ht : 0 ≤ T) :
    Tested (chain v hv) () (increment v) (readout ι) t i
      (fun B => checked G x i ε B (horizon t.val (scale v B)))
      (slack v) (scale v) x G ε atTop := by
  filter_upwards [eventually_gt_atTop (0:ℝ)] with B hb
  intro w hw
  change ((slack v B,polygon v B hv T w) ∈ innerStrip G x t i ε →
     checked G x i ε B (horizon t.val (scale v B)) w) ∧
    (checked G x i ε B (horizon t.val (scale v B)) w →
      (slack v B,polygon v B hv T w) ∈ outerStrip G x t i ε)
  constructor
  · intro h
    have hh := error_nn v hv hb
    exact ⟨lower v hv hg.down ht hb hw hx (show 0 ≤ 2*error v B by positivity)
      (fun _ => le_add_of_nonneg_right (by positivity)) h.1,
      lt_of_le_of_lt (observe_lower v hv t i hb) h.2⟩
  · rintro ⟨h,h'⟩
    have he : 2 * error v B ≤ slack v B := le_add_of_nonneg_right (inv_pos.mpr hb).le
    exact ⟨fun u => (upper v hv hg.down hg.nn hb hx (le_refl x) h u).trans he,
      (observe_upper v hv t i hb hx).trans (add_le_add h'.le he)⟩

theorem checked_limit (hx : 0 ≤ x) {γ ε : ℝ} (hg : Joint.Geometry G γ) (hi : Room G x)
    (ht : 0 < t.val) (he : 0 < ε) :
    Tendsto (fun B => (chain v hv).probability (horizon T (scale v B)) ()
      (checked G x i ε B (horizon t.val (scale v B)))) atTop
      (𝓝 ((Wiener.window (noise v hv) T).real (strip G x t i ε))) :=
  sample_limit (chain v hv) () () _ _ t i (centered v hv) hv (by convert walk_diagonal v hv using 1)
    hg hx hi ht he (scale_tendsto v hv) (slack_tendsto v hv)
    (walk_tested v hv t i hx hg (ht.le.trans t.property.2))

end RenewableSelfRevision.TraceWalk

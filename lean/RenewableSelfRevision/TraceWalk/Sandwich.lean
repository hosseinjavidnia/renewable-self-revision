import RenewableSelfRevision.TraceWalk.Polygon
import RenewableSelfRevision.TraceWalk.Events

/-! Any nonnegative start above x is bounded by the outer event at x.
A start at most d above x is bounded below by the inner event at x with
margin d plus one mesh width. -/
noncomputable section
namespace RenewableSelfRevision.TraceWalk
open scoped Classical
variable {ι : Type*} [Fintype ι] (v m : ι → ℝ) (G : Set (ι → ℝ)) (B : ℝ)
open Markov Markov.Law Coefficient
variable {G B} (hv : ∀ i, 0 < v i) {T : ℝ} {w : List (Step ι)} {x y : ι → ℝ}

theorem upper (hd : Downward G) (hn : ∀ y ∈ G, 0 ≤ y)
    (hb : 0 < B) (hx : 0 ≤ x) (hxy : x ≤ y) (ha : accepted G B y w) :
    (2 * error v B,polygon v B hv T w) ∈ outside G x T := by
  let c := scale v B
  let p := polygon v B hv T w
  intro t
  let k := horizon t.val c
  apply Upper.infDist_of_margin hd hn
    (mul_nonneg (by norm_num) (error_nn v hv hb)) (reflection_nn x T p t)
  refine ⟨_,ha k,fun i => ?_⟩
  apply (reflected_le_iff (Wiener.prefix_bounded p t i)).mpr
  have ht : |p t i - net B (w.take k) i| ≤ error v B := tracked v hv T w hb t i
  constructor
  · have hh := state_bound (x:=y) (w.take k) hb i
    linarith only [hh,hxy i,(abs_le.mp ht).2,error_nn v hv hb]
  · rintro _ ⟨s,rfl⟩
    let l := horizon s.val.val c
    have hl : l ≤ k :=
      Nat.floor_mono (mul_le_mul_of_nonneg_left (show s.val.val ≤ t.val from s.property) (sq_nonneg _))
    have hh := state_prefix (w.take k) hb (hx.trans hxy) i l
    rw [List.take_take,min_eq_left hl] at hh
    have hs : |p s.val i - net B (w.take l) i| ≤ error v B := tracked v hv T w hb s.val i
    change p t i - p s.val i ≤ _
    linarith only [hh,(abs_le.mp ht).2,(abs_le.mp hs).1]

theorem lower (hd : Downward G) (ht : 0 ≤ T) (hb : 0 < B)
    (hw : w.length = horizon T (scale v B))
    (hy : 0 ≤ y) {d : ℝ} (hd' : 0 ≤ d) (hxy : ∀ i, y i ≤ x i + d)
    (ha : (d + B⁻¹,polygon v B hv T w) ∈ inside G x T) : accepted G B y w := by
  obtain ⟨r,_,hr,ha⟩ := ha
  change d + B⁻¹ < r at hr
  let c := scale v B
  let p := polygon v B hv T w
  have hc : 0 < c := scale_pos v hv hb
  have he (k : ℕ) (hk : k ≤ w.length) : (k:ℝ)/c^2 ≤ T := by
    rw [div_le_iff₀ (by positivity),mul_comm]
    have hn : (w.length : ℝ) ≤ c^2*T := by rw [hw]; exact Nat.floor_le (by positivity)
    exact (Nat.cast_le.mpr hk).trans hn
  intro n
  let k := min n w.length
  have hk : k ≤ w.length := min_le_right _ _
  have hn : w.take n = w.take k := by
    rw [show k = _ from rfl,← List.take_take]
    simp
  rw [hn]
  let t : Time T := ⟨k/c^2,by positivity,he k hk⟩
  refine hd _ (ha t) _ (state_nn _ hb hy) (fun i => ?_)
  have hp : p t = net B (w.take k) := node v hv T w hb k rfl
  change state B y (w.take k) i ≤ Wiener.reflectionAt x p t i + r
  obtain ⟨hx,hp'⟩ := reflected_bounds (Wiener.prefix_bounded p t i) (x i) (p t i)
  rcases state_alternative (x:=y) (w.take k) hb i with h|⟨l,hl,h⟩
  · change x i + p t i ≤ Wiener.reflectionAt x p t i at hx
    rw [hp] at hx
    linarith only [hx,h,hxy i,hr,inv_pos.mpr hb]
  · rw [List.length_take,min_eq_left hk] at hl
    let s : Time T := ⟨l/c^2,by positivity,he l (hl.trans hk)⟩
    have hs : s ≤ t :=
      div_le_div_of_nonneg_right (Nat.cast_le.mpr hl) (sq_nonneg c)
    have hq := hp' _ (Set.mem_range_self (⟨s,hs⟩ : Set.Iic t))
    change p t i - p s i ≤ Wiener.reflectionAt x p t i at hq
    have hs' : p s = net B (w.take l) := node v hv T w hb l rfl
    rw [hp,hs'] at hq
    rw [List.take_take,min_eq_left hl] at h
    linarith only [hq,h,hr,hd']




end RenewableSelfRevision.TraceWalk

import RenewableSelfRevision.Contract.Cells

noncomputable section
namespace RenewableSelfRevision.Contract.Pool.Cells
open Set Filter Topology Markov Markov.Law Reserve
open scoped Classical

variable {S A I : Type*} [Fintype I]

variable (P : Cells S A I) {x y : I → ℝ} {D B d : ℝ} {u : List (I → ℝ)}
variable {r : ℝ}

structure Tracks (x : I → ℝ) (d D r : ℝ) : Prop where
  x_nn : 0 ≤ x
  d_nn : 0 ≤ d
  lower : d ≤ P.total x
  upper : P.total x ≤ d+D
  range_nn : 0 ≤ r
  range_le : r ≤ D
  range : spread r x

theorem single (h : P.Tracks x d D r) (p : I → ℝ) (hr : r + 2*‖p‖ ≤ D) :
    P.Tracks (move x p) (max 0 (d+P.total p)) D (r+2*‖p‖) := by
  have he := step_spread h.range_nn h.range p
  refine ⟨fun _ => le_max_left ..,le_max_left ..,?_,?_,add_nonneg h.range_nn
    (by positivity),hr,he⟩
  · exact (max_le_max le_rfl (add_le_add_right h.lower _)).trans (P.step_lower x p)
  · rcases P.spill he with hu|hu
    · linarith [h.upper,le_max_right (0:ℝ) (d+P.total p)]
    · linarith [le_max_left (0:ℝ) (d+P.total p)]

theorem listed (h : P.Tracks x d D r) (hr : r + toll u ≤ D) :
    P.Tracks (localRun x u) (run d (u.map P.total)) D (r+toll u) := by
  induction u generalizing x d r with
  | nil => simpa [toll,localRun,run]
  | cons p u ih =>
    have he : toll (p::u) = 2*‖p‖ + toll u := rfl
    rw [he,← add_assoc,List.map_cons,localRun,run]
    rw [he,← add_assoc] at hr
    exact ih (P.single h p ((le_add_of_nonneg_right (toll_nn u)).trans hr)) hr

theorem ideal_upper (hd : 0 ≤ d) (u : List (I → ℝ)) :
    run d (u.map P.total) ≤ d + toll u := by
  induction u generalizing d with
  | nil => simp [run,toll]
  | cons p u ih =>
    have hp : P.total p ≤ ‖p‖ :=
      P.total_upper (fun i => (le_abs_self _).trans (norm_le_pi_norm p i))
    have hm : max 0 (d+P.total p) ≤ d+2*‖p‖ :=
      max_le (by positivity) (by linarith [norm_nonneg p])
    rw [List.map_cons,run,show toll (p::u) = 2*‖p‖ + toll u from rfl,← add_assoc]
    exact (ih (le_max_left ..)).trans (add_le_add_right hm _)

theorem substeps (h : P.Tracks x d D r) (hr : r + toll u ≤ D) (k : ℕ) :
    P.Tracks (localRun x (u.take k)) (run d ((u.map P.total).take k)) D (r+toll (u.take k)) ∧
    P.total (localRun x (u.take k)) ≤ d + toll u + D := by
  rw [← List.map_take]
  have hh := P.listed h ((add_le_add_left (toll_take u k) r).trans hr)
  exact ⟨hh,hh.upper.trans (add_le_add_right
    ((P.ideal_upper h.d_nn _).trans (add_le_add_left (toll_take u k) d)) _)⟩

theorem small_cells (h : P.Tracks x d D r) (i : I) : x i ≤ d+D+D :=
  (P.close h.range i).trans (add_le_add h.upper h.range_le)

def stocked (B : ℝ) (x : I → ℝ) := ∀ i, x i + P.stock i ≤ B

theorem stocked_cap (h : P.stocked B x) (i : I) : x i ≤ B :=
  (le_add_of_nonneg_right (P.nn i)).trans (h i)

theorem local_safe (h : P.Tracks x d D r) (hr : r + toll u ≤ D)
    (hs : ∀ k, P.stocked B (localRun x (u.take k))) :
    safe B d (u.map P.total) := by
  intro v w he
  have hh := (P.substeps h hr v.length).1.lower
  rw [he,List.take_left] at hh
  exact hh.trans (P.total_upper (P.stocked_cap (hs _)))

variable [Fintype S] [Fintype A]

def K := Classical.choose (finite_bound (fun p : S × A => toll (P.packets p.1 p.2)))

theorem K_pos : 0 < P.K :=
  (Classical.choose_spec (finite_bound (fun p : S × A => toll (P.packets p.1 p.2)))).1

theorem K_bound (i : S) (a : A) : toll (P.packets i a) ≤ P.K :=
  (le_abs_self _).trans ((Classical.choose_spec
    (finite_bound (fun p : S × A => toll (P.packets p.1 p.2)))).2 (i,a))

def margin := P.K/(1-P.theta)

theorem margin_pos : 0 < P.margin := div_pos P.K_pos (sub_pos.mpr P.theta_lt)

theorem margin_identity : P.theta*P.margin+P.K=P.margin := by
  have he := sub_pos.mpr P.theta_lt
  unfold margin
  field_simp
  ring

def buffer := P.K+P.margin+P.margin+‖P.stock‖

theorem buffer_pos : 0 < P.buffer := by
  have hh := P.margin_pos
  have hk := P.K_pos
  unfold buffer
  positivity

theorem zero_tracks : P.Tracks 0 0 P.margin P.margin := by
  refine ⟨le_rfl,le_rfl,P.total_zero.symm.le,?_,P.margin_pos.le,le_rfl,fun _ _ => ?_⟩
  · rw [P.total_zero,zero_add]; exact P.margin_pos.le
  · exact le_add_of_nonneg_right P.margin_pos.le

end RenewableSelfRevision.Contract.Pool.Cells


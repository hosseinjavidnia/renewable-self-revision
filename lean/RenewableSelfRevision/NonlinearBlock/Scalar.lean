import RenewableSelfRevision.NonlinearBlock.Law
import RenewableSelfRevision.Leak.Optimum
import RenewableSelfRevision.Leak.Gap
import RenewableSelfRevision.Shortfall.Transfer

/-! Exact identification of the original scalar test with guarded
visits of the Euler chain, including the last stock of any word. -/
noncomputable section
namespace RenewableSelfRevision.NonlinearBlock.Scalar
open Markov RobinPass Wiener Nonlinear Leak Set Filter Topology MeasureTheory
open scoped NNReal Classical
variable {ℓ a δ B u r T d : ℝ}

abbrev book (ℓ : ℝ) := direct Y X (drain ℓ)

theorem corrected : Q.correct () Y = Y := by
  funext i j
  change Y i j + Q.corrector () (Q.row Y) i - Q.corrector () (Q.row Y) i = Y i j
  ring

theorem centered' : Q.center () (Q.row Y) = 0 := by
  simp [Law.center,RobinPass.centered]

theorem driver : Lower.lawMap Q () Y = L := by
  unfold Lower.lawMap
  rw [corrected]
  rfl

theorem guard (ha : 0 < a) (ha' : a ≤ 1) : Joint.Geometry (box a) a :=
  ⟨convex_Icc _ _,(Leak.domain ha).down,⟨fun _ => ha.le,le_rfl⟩,
    fun _ h i => (h.2 i).trans ha',fun _ h => h.1,ha,isCompact_Icc⟩

theorem out (ℓ B : ℝ) (x : Unit → ℝ) (j : Bool) :
    (book ℓ).out B () j x () = stroke ℓ B (x ()) j := by
  change max (0:ℝ) (x () + B⁻¹ * Y () j + 1/B^2 * (ℓ*(1-x ()))) = _
  rw [stroke,div_eq_inv_mul (Y () j),one_div,div_eq_inv_mul (ℓ*(1-x ()))]

theorem end_stock (ℓ B : ℝ) (x : Unit → ℝ) (w : List Bool) :
    last Q (book ℓ) B () x w () = finish ℓ B (x ()) w := by
  induction w generalizing x with
  | nil => rfl
  | cons j w ih =>
    rw [last,finish_cons]
    exact (ih _).trans (congrArg (fun y => finish ℓ B y w) (out ℓ B x j))

theorem safe (ℓ B a : ℝ) (x : Unit → ℝ) (hx : 0 ≤ x) (w : List Bool) :
    visits Q (book ℓ) B () x w ⊆ box a ↔ Safe ℓ a B (x ()) w := by
  have he (v : Unit → ℝ) (hv : 0 ≤ v) : v ∈ box a ↔ v () ≤ a :=
    ⟨fun h => h.2 (),fun h => ⟨hv,fun _ => h⟩⟩
  induction w generalizing x with
  | nil => rw [Safe,visits,Set.singleton_subset_iff,he _ hx]
  | cons j w ih =>
    rw [visits,Set.insert_subset_iff,he _ hx,Safe]
    change _ ∧ ∅ ∪ visits Q (book ℓ) B () ((book ℓ).out B () j x) w ⊆ _ ↔ _
    rw [empty_union]
    exact and_congr_right' ((ih _ ((book ℓ).nn B () j x hx)).trans (by rw [out]))

theorem usable_word (hl : 0 < ℓ) (ha : 0 < a) (ha' : a ≤ 1) (ht : 0 < T) (hd : 0 < d) :
    ∀ᶠ B in atTop, ∃ d' : ℝ, 0 ≤ d' ∧
      ∀ w : List Bool, w.length = Law.horizon T B → Q.scaledPath Y () T B w ∈
        returning X (drain ℓ) (box a) ht.le d →
      ∀ x : ℝ, 0 ≤ x → x ≤ d' → Safe ℓ a B x w ∧ finish ℓ B x w ≤ d' := by
  have hw := NonlinearBlock.inner Q () Y X (book ℓ) (drain_lip hl.le) (guard ha ha')
    (tracks_direct Q () Y X) ht hd
  rw [corrected] at hw
  filter_upwards [hw] with B hB
  refine ⟨d,hd.le,?_⟩
  intro w hlen hp x hx hx'
  let v : Unit → ℝ := fun _ => x
  have hv : 0 ≤ v := fun _ => hx
  obtain ⟨h1,h2⟩ := hB () w hlen hp v ⟨hv,fun _ => hx'⟩
  refine ⟨(safe _ _ _ v hv w).mp ?_,(end_stock ℓ B v w).symm.trans_le (h2.2 ())⟩
  intro y hy
  exact (Leak.domain ha).down _ (h1 y hy) y (visits_nn Q _ B () hv w y hy)
    (fun _ => le_add_of_nonneg_right (half_pos hd).le)

end RenewableSelfRevision.NonlinearBlock.Scalar
